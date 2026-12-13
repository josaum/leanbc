"""Small Lean exports. A pair differs only in the body reference of its last declaration."""
import json
import random

META = {"meta": {"exporter": {"name": "leanbc-test", "version": "0.1.0"},
                 "format": {"version": "3.1.0"}, "lean": {"version": "4.35.0",
                 "githash": "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"}}}


class Export:
    def __init__(self):
        self.rows = [META]
        self.names = {}
        self.levels = 0
        self.exprs = 0

    def name(self, name):
        if name not in self.names:
            self.names[name] = len(self.names) + 1
            self.rows.append({"in": self.names[name], "str": {"pre": 0, "str": name}})
        return self.names[name]

    def level(self, **node):
        self.levels += 1  # Level 0 is implicit, unlike expression 0.
        self.rows.append({"il": self.levels, **node})
        return self.levels

    def expr(self, **node):
        self.rows.append({"ie": self.exprs, **node})
        self.exprs += 1
        return self.exprs - 1

    def bind(self, kind, domain, body):
        return self.expr(**{kind: dict(name=0, binderInfo="default", type=domain, body=body)})

    def close(self, kind, domains, body):
        for domain in reversed(domains):
            body = self.bind(kind, domain, body)
        return body

    def const(self, name, *levels):
        return self.expr(const=dict(name=self.name(name), us=list(levels)))

    def decl(self, kind, name, ty, value=None, params=()):
        idx = self.name(name)
        data = dict(name=idx, type=ty, levelParams=[self.name(p) for p in params])
        if kind == "axiom":
            data.update(isUnsafe=False)
        else:
            data.update(value=value, all=[idx])
        if kind == "def":
            data.update(hints={"regular": 1}, safety="safe")
        return {kind: data}

    def pair(self, kind, ty, good, bad, params=(), name="candidate"):
        decls = [self.decl(kind, name, ty, body, params) for body in (good, bad)]
        prefix = "".join(json.dumps(row) + "\n" for row in self.rows)
        return tuple(prefix + json.dumps(d) + "\n" for d in decls)


def binder_variant(depth, valid):
    """Prove ∀ P : Prop, P → … → P, or return P itself instead of its proof."""
    e = Export()
    domains = [e.expr(sort=0)] + [e.expr(bvar=i) for i in range(depth)]
    ty = e.close("forallE", domains, e.expr(bvar=depth))
    good = e.close("lam", domains, e.expr(bvar=depth - 1))
    bad = e.close("lam", domains, e.expr(bvar=depth))
    return e.pair("thm", ty, good, bad, name="binderTest")[0 if valid else 1]


def universes(e, rng):
    """Embed level identities in random max/succ/imax contexts."""
    u, v = (e.level(param=e.name(p)) for p in ("u", "v"))
    a, b = rng.sample([u, v], 2)
    sv = e.level(succ=b)
    left, right = rng.choice([
        (e.level(max=[a, b]), e.level(max=[b, a])),
        (e.level(imax=[a, 0]), 0),
        (e.level(imax=[e.level(succ=0), a]), a),
        (e.level(max=[b, sv]), sv),
    ])
    for _ in range(rng.randint(2, 10)):
        op, level = rng.choice(["succ", "max", "imax"]), rng.choice([a, b, sv])
        left, right = (e.level(**{op: x if op == "succ" else [level, x]}) for x in (left, right))
    # A successor is strictly larger under every substitution.
    ty = e.expr(sort=e.level(succ=left))
    return e.pair("def", ty, e.expr(sort=right), e.expr(sort=e.level(succ=right)), ("u", "v"))


def imax_boundaries(e, rng):
    """Arithmetic identities that Lean 4.35 does not admit as definitional equalities."""
    params = ("u", "v", "w")
    a, b, c = rng.sample([e.level(param=e.name(p)) for p in params], 3)
    for _ in range(rng.randrange(6)):
        a = e.level(succ=a)
    ab = e.level(imax=[a, b])
    sb = e.level(succ=b)
    ac = e.level(imax=[a, c])
    left, right = rng.choice([
        (e.level(max=[ab, b]), ab),
        (e.level(imax=[a, sb]), e.level(max=[a, sb])),
        (e.level(imax=[a, e.level(max=[b, c])]), e.level(max=[ab, ac])),
        (e.level(imax=[a, ab]), ab),
    ])
    for _ in range(rng.randrange(12)):
        left, right = e.level(succ=left), e.level(succ=right)
    ty = e.expr(sort=e.level(succ=left))
    return e.pair("def", ty, e.expr(sort=left), e.expr(sort=right), params)


def parameter_order(e, rng):
    """Compare raw imax and max in a binder domain, with permuted parameter names."""
    x, y = rng.sample([f"p{i}" for i in range(32)], 2)
    u = e.level(param=e.name(x))
    v = e.level(param=e.name(y))
    for _ in range(rng.randint(1, 5)):
        v = e.level(succ=v)
    result = e.expr(bvar=0)
    target = e.level(max=[u, v])
    domain = e.expr(sort=target)
    ty = e.bind("forallE", domain, domain)
    raw = e.level(imax=[u, v])
    # Native imax preserves operand order. Native max sorts by parameter name.
    good, bad = (raw, e.level(succ=target)) if x < y else (target, raw)
    bodies = [e.bind("lam", e.expr(sort=l), result) for l in (good, bad)]
    return e.pair("def", ty, *bodies, params=rng.sample([x, y], 2))


def hypotheses(e, rng):
    """Select a witness of P among interleaved proofs of two distinct propositions."""
    prop = e.expr(sort=0)
    choices = [0, 1] + [rng.randrange(2) for _ in range(rng.randint(2, 24))]
    rng.shuffle(choices)
    domains = [prop, prop] + [e.expr(bvar=i + p) for i, p in enumerate(choices)]
    target = rng.randrange(2)
    ty = e.close("forallE", domains, e.expr(bvar=len(choices) + target))

    def witness(p):
        i = rng.choice([i for i, q in enumerate(choices) if q == p])
        return e.close("lam", domains, e.expr(bvar=len(choices) - i - 1))

    return e.pair("thm", ty, witness(target), witness(1 - target))


def dependent(e, rng):
    """Under A : Sort u and several x : A, preserve a captured x through beta and zeta."""
    u = e.level(param=e.name("u"))
    n = rng.randint(1, 20)
    domains = [e.expr(sort=u)] + [e.expr(bvar=i) for i in range(n)]
    a = e.expr(bvar=n)
    ty = e.close("forallE", domains, a)
    value = e.expr(bvar=rng.randrange(n))
    for _ in range(rng.randint(1, 10)):
        body = e.expr(bvar=rng.randrange(n + 1))
        if rng.getrandbits(1):
            value = e.expr(app=dict(fn=e.bind("lam", a, body), arg=value))
        else:
            value = e.expr(letE=dict(name=0, type=a, value=value, body=body, nondep=False))
    return e.pair("def", ty, e.close("lam", domains, value), e.close("lam", domains, a), ("u",))


def axioms(e, rng):
    """Follow a chain of definitions, ignoring unrelated axioms."""
    prop = e.expr(sort=0)
    for name in ("P", "Q"):
        e.rows.append(e.decl("axiom", name, prop))
    p, q = e.const("P"), e.const("Q")
    # Occasionally force the auditor to follow an axiom beyond its inline bit set.
    count = 260 if rng.randrange(10) == 0 else rng.randint(2, 24)
    for i in range(count):
        e.rows.append(e.decl("axiom", f"w{i}", p if i % 2 == 0 else q))
    selected = 258 if count == 260 else 2 * rng.randrange((count + 1) // 2)
    value = e.const(f"w{selected}")
    for j in range(rng.randint(1, 12)):
        name = f"helper{j}"
        e.rows.append(e.decl(rng.choice(["def", "thm"]), name, p, value))
        value = e.const(name)
    return e.pair("thm", p, value, e.const("w1"))


def instantiation(e, rng):
    """Apply a polymorphic identity with the right or wrong number of levels."""
    u = e.level(param=e.name("u"))
    domains = [e.expr(sort=u), e.expr(bvar=0)]
    ty = e.close("forallE", domains, e.expr(bvar=1))
    identity = e.close("lam", domains, e.expr(bvar=0))
    e.rows.append(e.decl("def", "ident", ty, identity, ("u",)))
    level = 0
    for _ in range(rng.randint(1, 15)):
        level = e.level(succ=level)
    e.rows.append(e.decl("axiom", "T", e.expr(sort=level)))
    t = e.const("T")
    e.rows.append(e.decl("axiom", "x", t))
    value = e.const("x")
    for _ in range(rng.randint(3, 14)):
        if rng.getrandbits(1):
            value = e.expr(letE=dict(name=0, type=t, value=value, body=e.expr(bvar=0), nondep=False))
        fn = e.expr(app=dict(fn=e.const("ident", level), arg=t))
        value = e.expr(app=dict(fn=fn, arg=value))
    wrong = e.const("ident", *rng.choice([(), (level, level)]))
    bad = e.expr(app=dict(fn=e.expr(app=dict(fn=wrong, arg=t)), arg=value))
    return e.pair("def", t, value, bad)


FAMILIES = (universes, hypotheses, dependent, axioms, instantiation, imax_boundaries, parameter_order)


def generate(seed, index):
    family = FAMILIES[index % len(FAMILIES)]
    return family.__name__, family(Export(), random.Random(f"{seed}/{index}"))
