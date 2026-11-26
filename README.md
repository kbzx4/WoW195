# Graffiti conjecture 195 — Lean 4 formalisation

This is a machine-checked proof of conjecture 195 of Fajtlowicz's *Written on the Wall*:

> For a connected graph G with Σ_v D(v) ≤ Σ_v E(v), the largest adjacency eigenvalue is at most max_v E(v).

Here E(v) and D(v) are the numbers of vertices at even and at odd distance from v; v itself counts in E(v). The
proof is described in the accompanying paper.

## Versions

- Lean `leanprover/lean4:v4.36.0` (see `lean-toolchain`)
- Mathlib `v4.36.0` (pinned in `lakefile.toml` and `lake-manifest.json`)

## Build

```
lake exe cache get     # download prebuilt Mathlib
lake build             # check the proofs
lake env lean AxiomCheck.lean
```

`AxiomCheck.lean` prints the axioms the main theorems use. The expected output is
`[propext, Classical.choice, Quot.sound]`, with no `sorryAx`. It also checks that the ASCII statement printed
in the paper has exactly the type of `wow195`.

## Contents

| file | content |
|---|---|
| `GraffitiLean/Spectral.lean` | Spectral theorem in orthogonal form. Rayleigh bound and its equality case. Nonnegative top eigenvector of an entrywise nonnegative symmetric matrix. Σλ² = tr A². |
| `GraffitiLean/Basic.lean` | Real adjacency matrix and its eigenvalues `eig G` (with multiplicity). |
| `GraffitiLean/WoW195.lean` | E(v), D(v), E′(v), the odd-distance graph. Hong–Shu–Fang-type inequality `hsf`. Main results `wow195` and `wow195_excl`. |

Main statements:

```lean
theorem Graffiti.hsf (H : SimpleGraph V) [DecidableRel H.Adj] (δ : ℕ) (hδ : ∀ v, δ ≤ H.degree v)
    {μ : ℝ} (hmax : ∀ j, eig H j ≤ μ) (hμ : ∃ j, eig H j = μ) :
    μ ^ 2 - ((δ : ℝ) - 1) * μ ≤ 2 * (H.edgeFinset.card : ℝ) - ((Fintype.card V : ℝ) - 1) * δ

theorem Graffiti.wow195 (G : SimpleGraph V) [DecidableRel G.Adj] (_hconn : G.Connected)
    (hDE : ∑ v, oddCount G v ≤ ∑ v, evenCount G v) (i : V) :
    eig G i ≤ ((Finset.univ.sup (evenCount G) : ℕ) : ℝ)

theorem Graffiti.wow195_excl (G : SimpleGraph V) [DecidableRel G.Adj] (_hconn : G.Connected)
    (hDE : ∑ v, oddCount G v ≤ ∑ v, evenCountExcl G v) (i : V) :
    eig G i ≤ ((Finset.univ.sup (evenCountExcl G) : ℕ) : ℝ)
```

## Notes

- The connectedness hypothesis is not used in the proof. Mathlib's `SimpleGraph.dist` is 0 between vertices in
  different components, so under that convention the statements also hold for disconnected graphs.
- Only the inequalities are formalised. The paper proves the equality cases (n/2-regular, and (n−1)/2-regular for
  `wow195_excl`), but those proofs are not formalised.
