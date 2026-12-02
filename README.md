# Choosing marginal counters for a Boolean conjunction

Which joint counters reduce uncertainty about the chance that every guard passes? For a cover of `b` scopes, two workloads with identical counter tables can differ by `1 − 1/b` exactly when `b` coordinates can be chosen with at most one in each measured scope. Testing equality is NP-complete. Deciding whether a budget of optional pair counters can break equality is Σ₂ᵖ-complete, even for parts of size at most three. The technical note gives a quantitative gap and shows how the width controls regret for a binary optimization decision. [Read the six-page PDF](manuscript/counter-design.pdf) · [Typst source](manuscript/counter-design.typ) · [Bibliography](manuscript/references.bib)

The result assumes exact marginal tables, a restricted measurement menu, and arbitrary Boolean traces. A known conjunction could also be counted directly if that measurement were available. Compiler feasibility and performance remain open. The manuscript and checks were prepared with machine assistance.

## Reproduce the checks

From the repository root, use [elan](https://lean-lang.org/install/) with the committed Lean and mathlib pins. The final command reports the axiom dependencies of all thirteen audited declarations.

```sh
sed -n 's/^import //p' ProfileAdvice.lean | xargs lake exe cache get
lake build
lake env lean -j1 -DwarningAsError=true ProfileAdvice.lean
lake env lean -j1 -DwarningAsError=true Audit.lean
```

Lean checks the weighted cover inequality, packing extraction from local supports, and the final algebraic gap bound. [Cover](ProfileAdvice.lean#L88) · [Packing](ProfileAdvice.lean#L120) · [Gap](ProfileAdvice.lean#L151)

It also checks true-literal witnesses, clause enables, clause splitting, and the advice inequalities. The manuscript derives the support hypotheses from equality of probabilities, proves the conflict-probability estimate, and assembles the reductions and input-size bounds. [Clause gadgets](ProfileAdvice.lean#L183) · [Decision inequalities](ProfileAdvice.lean#L19) · [Axiom audit](Audit.lean)

With Python 3.11 and the pinned NumPy and SciPy versions, run the LP and enumeration checks in an isolated environment.

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install -r checks/requirements.txt
python checks/check_profiles.py
python checks/check_criterion.py
python checks/check_design.py
```

The LPs check 21 window systems, three graph instances, and 192 small cover/menu combinations. The enumeration checks cover 76 clause selections and 2,541 rational decision parameters. The reference build uses the `typst` Python binding 0.15.2, which reports compiler version 0.15.1 in the PDF metadata.

```sh
python -m pip install typst==0.15.2
python -c "import typst; typst.compile('manuscript/counter-design.typ', output='manuscript/counter-design.pdf')"
```
