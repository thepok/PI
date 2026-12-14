# Pi Lab

**Does every finite string of digits appear somewhere in π?**

This is open. Pi Lab develops machine-checked Lean 4 results and
separately labeled experiments and proof sketches. It carries a standing prize:

> ## 💰 USD 500 for a Lean proof
>
> Paid to the first person who submits a pull request proving
> `Theory.PiDigits.V1`, exactly as stated in
> [`TheoryLib/PiDigits/T7Statements.lean`](TheoryLib/PiDigits/T7Statements.lean),
> that builds with the pinned toolchain and uses no axioms beyond
> `propext`, `Classical.choice`, and `Quot.sound`.
> Offered by Marcel Richter, who already spends a few hundred dollars a month
> on this question and considers that a bargain. Full rules:
> [`BOUNTY.md`](BOUNTY.md).

```lean
/-- V1 (canonical): every finite decimal digit string occurs contiguously in pi. -/
def V1 : Prop :=
  ∀ s : List (Fin 10), ∃ n : ℕ, ∀ i : ℕ, ∀ hi : i < s.length,
    piDigit (n + i) = s.get ⟨i, hi⟩
```

Nothing in this repository proves V1. What it contains is the map of where
the known roads end, and a precise statement of the first thing anyone would
have to prove to get past them.

## Start here

1. **Understand the gap:** read the opening of [FRONTIER.md](FRONTIER.md)
   for the exact target and the first missing input.
2. **Pick a smaller target:** can we show that [three distinct digits recur
   in π](knowledge/pi/results/intermediate/20261213-three-recurrent-digits.md)?
   The [open problems](knowledge/pi/workstreams/OPEN_PROBLEMS.md) list other targets.
3. **Avoid repeating a dead end:** read the
   [attempt ledger](knowledge/pi/workstreams/ATTEMPT_LEDGER.md).
   The [Ridout route audit](knowledge/pi/results/negative/20261213-ridout-decimal-separator.md)
   shows why stronger rational-approximation bounds alone do not force a
   prescribed next word.

The core test is simple: if a number that avoids the target word also
satisfies your premise, the premise alone cannot prove the desired hit.

## What is inside

| Where | What |
| --- | --- |
| [`FRONTIER.md`](FRONTIER.md) | The research map: target ladder, the first open lemma, admission tests for new ideas. |
| [`TheoryLib/`](TheoryLib/) + [`audit/AxiomAudit.lean`](audit/AxiomAudit.lean) | The verified Lean core. Every theorem behind a research claim is registered in the audit. |
| [`knowledge/pi/workstreams/`](knowledge/pi/workstreams/) | Target specification, named open problems, the attempt ledger (what was tried, why it died, what would reopen it). |
| [`knowledge/pi/results/`](knowledge/pi/results/) | Machine-checked, intermediate, and negative results. |
| [`workflows/`](workflows/) | Reproducible experiments and the verification gate. |

Verify the Lean core and the axiom audit with:

```powershell
pwsh workflows/verification/check.ps1
```

## Rules of the house

- No `sorry`, `admit`, `native_decide`, or new axioms. Ever.
- Finite computation falsifies and refines; it never proves.
- Claims use exactly one label: `experiment`, `conjecture`, `proof sketch`,
  `machine-checked`, `literature-checked`, `candidate resolution`,
  `verified resolution`. Labels are never upgraded silently.
- Before building on a property of π, run the separator test: if a
  digit-avoiding number shares the property, it cannot prove V1.

## Contributing

Pull requests are welcome for verified Lean results, falsification
experiments, and corrections to the ledger. A named, testable, surprising
conjecture about π, with an experiment that could kill it, is worth more here
than another closed route. Read [`AGENTS.md`](AGENTS.md) first; it applies to
humans and agents alike.

## License and citation

Lean sources, scripts, and build configuration are under the
[Apache License 2.0](LICENSE). `FRONTIER.md`, everything under `knowledge/`,
and the target specification are under [CC BY 4.0](LICENSE-docs). The π-digit
data file carries its own provenance note in
[`workflows/experiments/data/README.md`](workflows/experiments/data/README.md).
Contributions are accepted under the license of the path they touch.

Cite the repository with GitHub's **Cite this repository** button, generated
from [`CITATION.cff`](CITATION.cff). Include a permalink to the exact Git
commit used, or cite an archived release when one is available.

## Papers

Drafts and citation guidance for the research article and technical companion
note are available under [`papers/`](papers/).
