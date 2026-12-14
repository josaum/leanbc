---
status: "accepted"
date: 2026-12-14
deciders: "Dionisio Chiuratto Agourakis (@josaum)"
consulted: "N/A"
informed: "N/A"
---

# ADR-0000: Adopt MADR 4.0.0 & 3-Tier Antigravity SWE OS

## Context and Problem Statement
Engineering standards, architectural decisions, invariants, and verification workflows drift over time unless captured in version-controlled, progressive-disclosure artifacts enforced by automated checks.

## Considered Options
- Option 1: Adopt a 3-tier Antigravity Engineering OS (concise `AGENTS.md` + scoped rules, on-demand skills, deterministic hooks/validator) with immutable MADR 4.0.0 ADRs and living engineering/research docs.
- Option 2: Keep a single monolithic prompt file with ad-hoc prose documentation.
- Option 3: No formal engineering governance artifacts.

## Decision Outcome
Chosen option: **Option 1**, because progressive disclosure protects context budgets while deterministic hooks and strict validation keep standards enforceable over time.

### Consequences
- **Good:** Clear invariants, auditable architectural history, explicit tech debt, and fast session continuity.
- **Bad / Tradeoffs:** Small upfront discipline to update `SESSION_LOG.md`, `INVARIANTS.md`, and `TECH_DEBT.md` at milestone boundaries.
