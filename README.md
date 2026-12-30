# 987 is the largest Fibonacci number with nonincreasing decimal digits

**Oleg Alekseevich Zubkov · Зубков Олег Алексеевич**  
[Zenodo · DOI 10.5281/zenodo.25798733](https://doi.org/10.5281/zenodo.25798733) · [Paper (PDF)](paper/Fibonacci987.pdf) · [Lean theorem](Fibonacci987.lean) · [Verification output](verification.txt) · [OEIS A273003](https://oeis.org/A273003)

**Theorem.** The largest Fibonacci number whose decimal digits are already in nonincreasing order is **987 = F₁₆**. Equal adjacent digits are allowed. The sequence starts with F₀ = 0 and F₁ = 1.

The proof bounds the length of each run of equal digits using Matveev’s theorem. The initial bound on the index is 10¹⁷⁰. Four rounds use information from both ends of a decimal expansion, reducing the bound successively to 10¹⁰⁵, 10⁷¹, 10³⁷ and 500. The Lean kernel checks the remaining indices.

## Verify

Install Git, [elan](https://github.com/leanprover/elan) and Python 3.9 or later. Run in the repository root.

```sh
python3 verify.py
```

The script retrieves the mathlib cache, builds the project and checks the axioms of the theorem and its main dependencies. Internet access and ample disk space are required for the initial build. The checked run used Lean 4.36.0, unpacked upstream source archives at the ten pinned revisions and a populated cache. The original command used the optional `--packages` and `--skip-cache` arguments. The ordinary Git download on a fresh machine was not tested.

[The verification log](verification.txt) records only `propext`, `Classical.choice` and `Quot.sound`. The paper is a guide to the checked proof. The project is independent of Left to Solve's submission checker and makes no claim to a platform award or priority.

## Provenance

Oleg Alekseevich Zubkov contributed the [reduction](https://github.com/lefttosolve2/open-math-agents/pull/113857), the proof of the block inequality and the integration of the Lean proof, with OpenAI Codex assistance in mathematics, code and writing. [Earlier computational argument and scripts](https://github.com/olegalekseevichzu-web/open-math-agents/tree/950d75f693e5b227eaff53060c5d854246949754/research/oeis-a273003).

The [upstream Lean files](https://github.com/lefttosolve2/open-math-agents/tree/27ef7f7c734a2d462aad731414de1aa322c4e3c0) retain their credits. The statement is by @eltociear, the initial reduction by @Ciphore, the membership proof by @RiverMint78 and the finite prefix and suffix proofs by @vincentkoc. We adapted their imports, declaration names and module layout. OEIS A273003 is due to Alonso del Arte. The real three-base estimate uses [Matveev.Statement](https://github.com/jcobosmeta/lean-matveev-theorem/tree/4ecdc9f1dc6bac40a7f61ca41f620b176704e550) and adapts a numerical bound from [@barislabs](https://github.com/barislabs/open-math-agents/blob/3a5d6d4029b9224aa0936db0ecf0697dec0c1ff5/research/oeis-a272615/A272615.lean#L1559).

The optional [parallel version](parallel/) splits the suffix verification into seven groups. To use it, copy the files from `parallel/Fibonacci987/` into `Fibonacci987/` in a separate working copy, replacing Suffix.lean. Both versions were checked.

[Russian documentation](README.ru.md) · [Citation](CITATION.cff) · [License](LICENSE) · [Upstream notice](NOTICE)
