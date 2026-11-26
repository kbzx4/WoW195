import Mathlib

/-!
# Spectral facts for real symmetric matrices

Everything here is derived from a single use of Mathlib's spectral theorem
(`Graffiti.exists_orthogonal_diag`); the other lemmas are elementary matrix algebra.

* `quad_form`                : `xᵀAx = Σ dⱼ yⱼ²` and `xᵀx = Σ yⱼ²` with `y = Uᵀx`
* `rayleigh_le`              : `xᵀAx ≤ μ · xᵀx` when `μ` bounds every eigenvalue
* `eq_smul_of_rayleigh_eq`   : equality in `rayleigh_le` forces `Ax = μx`
* `exists_unit_rayleigh`     : every eigenvalue is `zᵀAz` for a unit vector `z`
* `sum_sq_eigenvalues`       : `Σ λⱼ² = tr (A A)`
* `exists_nonneg_top_eigvec` : an entrywise nonnegative symmetric matrix has a nonnegative unit
  eigenvector for its largest eigenvalue (the only part of Perron–Frobenius that is needed)
-/

open Matrix

namespace Graffiti

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Spectral theorem for a real symmetric matrix, in orthogonal-matrix form. -/
theorem exists_orthogonal_diag {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    ∃ U : Matrix n n ℝ, U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧ A = U * diagonal hA.eigenvalues * Uᵀ := by
  have hs : star (hA.eigenvectorUnitary : Matrix n n ℝ) =
      (hA.eigenvectorUnitary : Matrix n n ℝ)ᵀ := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  refine ⟨hA.eigenvectorUnitary, ?_, ?_, ?_⟩
  · rw [← hs]; exact Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2
  · rw [← hs]; exact Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
  · have h := hA.spectral_theorem
    have hd : (diagonal (RCLike.ofReal ∘ hA.eigenvalues) : Matrix n n ℝ) =
        diagonal hA.eigenvalues := by
      congr 1
    rw [hd, Unitary.conjStarAlgAut_apply, hs] at h
    exact h

/-- The quadratic form and the squared norm in eigen-coordinates `y = Uᵀ x`. -/
theorem quad_form {A U : Matrix n n ℝ} {d : n → ℝ} (hUU : U * Uᵀ = 1)
    (hA : A = U * diagonal d * Uᵀ) (x : n → ℝ) :
    x ⬝ᵥ (A *ᵥ x) = ∑ j, d j * (Uᵀ *ᵥ x) j ^ 2 ∧ x ⬝ᵥ x = ∑ j, (Uᵀ *ᵥ x) j ^ 2 := by
  have hy : x ᵥ* U = Uᵀ *ᵥ x := (mulVec_transpose U x).symm
  constructor
  · rw [hA, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, hy]
    simp only [dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun j _ => by ring
  · have h : (Uᵀ *ᵥ x) ⬝ᵥ (Uᵀ *ᵥ x) = x ⬝ᵥ x := by
      calc (Uᵀ *ᵥ x) ⬝ᵥ (Uᵀ *ᵥ x) = (x ᵥ* U) ⬝ᵥ (Uᵀ *ᵥ x) := by rw [hy]
        _ = x ⬝ᵥ (U *ᵥ (Uᵀ *ᵥ x)) := (dotProduct_mulVec _ _ _).symm
        _ = x ⬝ᵥ x := by rw [mulVec_mulVec, hUU, one_mulVec]
    rw [← h]
    simp only [dotProduct, sq]

/-- Rayleigh bound: `xᵀAx ≤ μ xᵀx` whenever `μ` is at least every eigenvalue. -/
theorem rayleigh_le {A : Matrix n n ℝ} (hA : A.IsHermitian) {μ : ℝ}
    (hμ : ∀ j, hA.eigenvalues j ≤ μ) (x : n → ℝ) : x ⬝ᵥ (A *ᵥ x) ≤ μ * (x ⬝ᵥ x) := by
  obtain ⟨U, hUU, -, hAU⟩ := exists_orthogonal_diag hA
  obtain ⟨h1, h2⟩ := quad_form hUU hAU x
  rw [h1, h2, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hμ j) (sq_nonneg _)

/-- Equality in the Rayleigh bound forces `x` to be an eigenvector for `μ`. -/
theorem eq_smul_of_rayleigh_eq {A : Matrix n n ℝ} (hA : A.IsHermitian) {μ : ℝ}
    (hμ : ∀ j, hA.eigenvalues j ≤ μ) {x : n → ℝ} (hx : x ⬝ᵥ (A *ᵥ x) = μ * (x ⬝ᵥ x)) :
    A *ᵥ x = μ • x := by
  obtain ⟨U, hUU, -, hAU⟩ := exists_orthogonal_diag hA
  obtain ⟨h1, h2⟩ := quad_form hUU hAU x
  have hsum : ∑ j, (μ - hA.eigenvalues j) * (Uᵀ *ᵥ x) j ^ 2 = 0 := by
    have e : ∑ j, (μ - hA.eigenvalues j) * (Uᵀ *ᵥ x) j ^ 2
        = μ * ∑ j, (Uᵀ *ᵥ x) j ^ 2 - ∑ j, hA.eigenvalues j * (Uᵀ *ᵥ x) j ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e, ← h1, ← h2, hx, sub_self]
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
    mul_nonneg (sub_nonneg.mpr (hμ j)) (sq_nonneg ((Uᵀ *ᵥ x) j))).mp hsum
  have hD : diagonal hA.eigenvalues *ᵥ (Uᵀ *ᵥ x) = μ • (Uᵀ *ᵥ x) := by
    funext j
    rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    rcases mul_eq_zero.mp (hterm j (Finset.mem_univ j)) with h | h
    · rw [sub_eq_zero.mp h]
    · rw [(pow_eq_zero_iff two_ne_zero).mp h, mul_zero, mul_zero]
  calc A *ᵥ x = (U * diagonal hA.eigenvalues * Uᵀ) *ᵥ x := by rw [← hAU]
    _ = U *ᵥ (diagonal hA.eigenvalues *ᵥ (Uᵀ *ᵥ x)) := by
        rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
    _ = μ • x := by rw [hD, mulVec_smul, mulVec_mulVec, hUU, one_mulVec]

/-- Every eigenvalue is the Rayleigh quotient of a unit vector. -/
theorem exists_unit_rayleigh {A : Matrix n n ℝ} (hA : A.IsHermitian) (i : n) :
    ∃ z : n → ℝ, z ⬝ᵥ z = 1 ∧ z ⬝ᵥ (A *ᵥ z) = hA.eigenvalues i := by
  obtain ⟨U, hUU, hUtU, hAU⟩ := exists_orthogonal_diag hA
  refine ⟨U *ᵥ Pi.single i 1, ?_⟩
  obtain ⟨h1, h2⟩ := quad_form hUU hAU (U *ᵥ Pi.single i 1)
  have hy : Uᵀ *ᵥ (U *ᵥ Pi.single i 1) = Pi.single i 1 := by
    rw [mulVec_mulVec, hUtU, one_mulVec]
  rw [hy] at h1 h2
  refine ⟨?_, ?_⟩
  · rw [h2, Finset.sum_eq_single i (fun j _ hj => by simp [hj])
      (fun h => absurd (Finset.mem_univ i) h)]
    simp
  · rw [h1, Finset.sum_eq_single i (fun j _ hj => by simp [hj])
      (fun h => absurd (Finset.mem_univ i) h)]
    simp

/-- `Σ dⱼ² = tr (A A)` for `A = U diag(d) Uᵀ` with `UᵀU = 1`. -/
theorem sum_sq_of_decomp {A U : Matrix n n ℝ} {d : n → ℝ} (hUtU : Uᵀ * U = 1)
    (hA : A = U * diagonal d * Uᵀ) : ∑ j, d j ^ 2 = (A * A).trace := by
  have hAA : A * A = U * (diagonal d * diagonal d) * Uᵀ := by
    rw [hA]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᵀ U, hUtU, Matrix.one_mul]
  rw [hAA, trace_mul_comm, ← Matrix.mul_assoc, hUtU, Matrix.one_mul, diagonal_mul_diagonal,
    trace_diagonal]
  simp only [sq]

theorem sum_sq_eigenvalues {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    ∑ j, hA.eigenvalues j ^ 2 = (A * A).trace := by
  obtain ⟨U, -, hUtU, hAU⟩ := exists_orthogonal_diag hA
  exact sum_sq_of_decomp hUtU hAU

omit [DecidableEq n] in
/-- For a symmetric `B`: `x ⬝ (B y) = (B x) ⬝ y`. -/
theorem dot_mulVec_symm {B : Matrix n n ℝ} (hB : Bᵀ = B) (x y : n → ℝ) :
    x ⬝ᵥ (B *ᵥ y) = (B *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hB]

omit [DecidableEq n] in
/-- For an entrywise nonnegative `B`, replacing `z` by `|z|` does not decrease `zᵀBz`. -/
theorem quad_le_quad_abs {B : Matrix n n ℝ} (hB : ∀ i j, 0 ≤ B i j) (z : n → ℝ) :
    z ⬝ᵥ (B *ᵥ z) ≤ (fun i => |z i|) ⬝ᵥ (B *ᵥ fun i => |z i|) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  calc z i * (B i j * z j) ≤ |z i * (B i j * z j)| := le_abs_self _
    _ = |z i| * (B i j * |z j|) := by rw [abs_mul, abs_mul, abs_of_nonneg (hB i j)]

omit [DecidableEq n] in
/-- Entrywise monotonicity of the quadratic form on nonnegative vectors. -/
theorem quad_mono {A B : Matrix n n ℝ} (h : ∀ i j, A i j ≤ B i j) (x : n → ℝ)
    (hx : ∀ i, 0 ≤ x i) : x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h i j) (hx j)) (hx i)

/-- An entrywise nonnegative symmetric matrix has a nonnegative unit eigenvector for its
largest eigenvalue. -/
theorem exists_nonneg_top_eigvec {B : Matrix n n ℝ} (hB : B.IsHermitian)
    (hnn : ∀ i j, 0 ≤ B i j) {μ : ℝ} (hmax : ∀ j, hB.eigenvalues j ≤ μ)
    (hμ : ∃ j, hB.eigenvalues j = μ) :
    ∃ y : n → ℝ, (∀ i, 0 ≤ y i) ∧ y ⬝ᵥ y = 1 ∧ B *ᵥ y = μ • y := by
  obtain ⟨j₀, rfl⟩ := hμ
  obtain ⟨z, hz1, hz2⟩ := exists_unit_rayleigh hB j₀
  have hw : (fun i => |z i|) ⬝ᵥ (fun i => |z i|) = 1 := by
    rw [← hz1]; simp only [dotProduct, abs_mul_abs_self]
  refine ⟨fun i => |z i|, fun i => abs_nonneg _, hw, ?_⟩
  apply eq_smul_of_rayleigh_eq hB hmax
  apply le_antisymm (rayleigh_le hB hmax _)
  rw [hw, mul_one, ← hz2]
  exact quad_le_quad_abs hnn z

end Graffiti
