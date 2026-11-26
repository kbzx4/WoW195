import GraffitiLean.Spectral

/-!
# Adjacency matrices of simple graphs over `ℝ`

`eig G` is the (multi)set of adjacency eigenvalues of `G`, indexed by the vertices, as given by
Mathlib's `Matrix.IsHermitian.eigenvalues` (BDF glossary: "eigenvalues" = adjacency eigenvalues).
-/

open Matrix

namespace Graffiti

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem adjMatrix_isHermitian (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.adjMatrix ℝ).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [conjTranspose_eq_transpose_of_trivial]
  exact G.transpose_adjMatrix

/-- The adjacency eigenvalues of `G` (with multiplicity, indexed by `V`). -/
noncomputable abbrev eig (G : SimpleGraph V) [DecidableRel G.Adj] : V → ℝ :=
  (adjMatrix_isHermitian G).eigenvalues

omit [Fintype V] [DecidableEq V] in
theorem adjMatrix_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    0 ≤ G.adjMatrix ℝ i j := by
  rw [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num

omit [Fintype V] [DecidableEq V] in
theorem adjMatrix_mono {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : G ≤ H) (i j : V) : G.adjMatrix ℝ i j ≤ H.adjMatrix ℝ i j := by
  by_cases h1 : G.Adj i j
  · have h2 : H.Adj i j := h h1
    simp [SimpleGraph.adjMatrix_apply, h1, h2]
  · simp only [SimpleGraph.adjMatrix_apply, h1, ↓reduceIte]
    split_ifs <;> norm_num

/-- `Σ λᵢ² = 2m`. -/
theorem sum_sq_eig (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ j, eig G j ^ 2 = 2 * (G.edgeFinset.card : ℝ) := by
  rw [sum_sq_eigenvalues, Matrix.trace]
  simp only [diag_apply, SimpleGraph.adjMatrix_mul_self_apply_self]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

end Graffiti
