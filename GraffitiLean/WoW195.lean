import GraffitiLean.Basic

/-!
# Written on the Wall, conjecture 195

WoW Nos. 181–204 concern connected graphs with `Σ_v D(v) ≤ Σ_v E(v)`, where `E(v)` (`D(v)`) is
the number of vertices at even (odd) distance from `v`, `v` itself included in `E(v)`
(WoW No. 96; BDF glossary).  No. 195: "The maximum eigenvalue ≤ maximum of E."

* `hsf`        : the Hong–Shu–Fang inequality `λ_max² − (δ−1) λ_max ≤ 2e − (n−1) δ`
                 (proved here from scratch; the Perron vector is only used through
                 `exists_nonneg_top_eigvec`),
* `wow195`     : the conjecture,
* `wow195_excl`: the variant in which `E(v)` does not count `v` itself.

The proof never uses connectedness (Mathlib's `dist` is `0` between different components);
the hypothesis is kept only to match the conjecture's scope.
-/

open Matrix

namespace Graffiti

variable {V : Type*} [Fintype V] [DecidableEq V]

section HSF

/-- Row-sum estimate: `Σ_{w ∼ v} d(w) ≤ 2e − (n−1)δ + (δ−1) d(v)`. -/
theorem sum_nbr_degree_le (H : SimpleGraph V) [DecidableRel H.Adj] (δ : ℕ)
    (hδ : ∀ v, δ ≤ H.degree v) (v : V) :
    (∑ w ∈ H.neighborFinset v, (H.degree w : ℝ)) ≤
      (2 * (H.edgeFinset.card : ℝ) - ((Fintype.card V : ℝ) - 1) * δ) +
        ((δ : ℝ) - 1) * H.degree v := by
  have hv : v ∈ (H.neighborFinset v)ᶜ := by simp
  have htot : ∑ w, (H.degree w : ℝ) = 2 * (H.edgeFinset.card : ℝ) := by
    exact_mod_cast H.sum_degrees_eq_twice_card_edges
  have hsplit := Finset.sum_add_sum_compl (H.neighborFinset v) (fun w => (H.degree w : ℝ))
  have herase := Finset.add_sum_erase (H.neighborFinset v)ᶜ (fun w => (H.degree w : ℝ)) hv
  have hlow : (((H.neighborFinset v)ᶜ.erase v).card : ℝ) * δ ≤
      ∑ w ∈ (H.neighborFinset v)ᶜ.erase v, (H.degree w : ℝ) := by
    have := Finset.card_nsmul_le_sum ((H.neighborFinset v)ᶜ.erase v)
      (fun w => (H.degree w : ℝ)) (δ : ℝ) (fun w _ => by exact_mod_cast hδ w)
    simpa [nsmul_eq_mul] using this
  have hcard : (((H.neighborFinset v)ᶜ.erase v).card : ℝ) =
      (Fintype.card V : ℝ) - 1 - H.degree v := by
    have h1 := Finset.card_erase_add_one hv
    have h2 := Finset.card_compl (H.neighborFinset v)
    have h3 := H.card_neighborFinset_eq_degree v
    have h4 := Finset.card_le_univ (H.neighborFinset v)
    have h5 : ((H.neighborFinset v)ᶜ.erase v).card + 1 + H.degree v = Fintype.card V := by
      omega
    have h6 : (((H.neighborFinset v)ᶜ.erase v).card : ℝ) + 1 + H.degree v =
        Fintype.card V := by exact_mod_cast h5
    linarith
  rw [hcard] at hlow
  nlinarith [hsplit, herase, htot, hlow]

/-- **Hong–Shu–Fang.** If `δ` is at most every degree of `H` and `μ` is the largest adjacency
eigenvalue of `H`, then `μ² − (δ−1)μ ≤ 2e − (n−1)δ`. -/
theorem hsf (H : SimpleGraph V) [DecidableRel H.Adj] (δ : ℕ) (hδ : ∀ v, δ ≤ H.degree v)
    {μ : ℝ} (hmax : ∀ j, eig H j ≤ μ) (hμ : ∃ j, eig H j = μ) :
    μ ^ 2 - ((δ : ℝ) - 1) * μ ≤
      2 * (H.edgeFinset.card : ℝ) - ((Fintype.card V : ℝ) - 1) * δ := by
  obtain ⟨y, hy0, hyy, hBy⟩ :=
    exists_nonneg_top_eigvec (adjMatrix_isHermitian H) (adjMatrix_nonneg H) hmax hμ
  set C : ℝ := 2 * (H.edgeFinset.card : ℝ) - ((Fintype.card V : ℝ) - 1) * δ with hC
  set s : ℝ := ∑ v, y v with hs_def
  have hs : 0 < s := by
    rcases (Finset.sum_nonneg fun v _ => hy0 v : (0 : ℝ) ≤ ∑ v, y v).lt_or_eq with h | h
    · exact h
    · exfalso
      have hz := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => hy0 v).mp h.symm
      have h0 : y ⬝ᵥ y = 0 := by simp [dotProduct, hz]
      rw [hyy] at h0
      exact one_ne_zero h0
  have hBt : (H.adjMatrix ℝ)ᵀ = H.adjMatrix ℝ := H.transpose_adjMatrix
  have hB1 : (H.adjMatrix ℝ *ᵥ fun _ => (1 : ℝ)) = fun v => (H.degree v : ℝ) := by
    funext v
    rw [SimpleGraph.adjMatrix_mulVec_apply]
    simp
  have hone : (fun _ => (1 : ℝ)) ⬝ᵥ y = s := by simp [dotProduct, hs_def]
  have hdy : (fun v => (H.degree v : ℝ)) ⬝ᵥ y = μ * s := by
    rw [← hB1, ← dot_mulVec_symm hBt, hBy, dotProduct_smul, smul_eq_mul, hone]
  have hBBy : H.adjMatrix ℝ *ᵥ (H.adjMatrix ℝ *ᵥ y) = (μ ^ 2) • y := by
    rw [hBy, mulVec_smul, hBy, smul_smul, sq]
  have hkey : μ ^ 2 * s =
      (H.adjMatrix ℝ *ᵥ (H.adjMatrix ℝ *ᵥ fun _ => (1 : ℝ))) ⬝ᵥ y := by
    calc μ ^ 2 * s = (fun _ => (1 : ℝ)) ⬝ᵥ (H.adjMatrix ℝ *ᵥ (H.adjMatrix ℝ *ᵥ y)) := by
          rw [hBBy, dotProduct_smul, smul_eq_mul, hone]
      _ = (H.adjMatrix ℝ *ᵥ fun _ => (1 : ℝ)) ⬝ᵥ (H.adjMatrix ℝ *ᵥ y) :=
          dot_mulVec_symm hBt _ _
      _ = _ := dot_mulVec_symm hBt _ _
  have hle : (H.adjMatrix ℝ *ᵥ (H.adjMatrix ℝ *ᵥ fun _ => (1 : ℝ))) ⬝ᵥ y ≤
      C * s + ((δ : ℝ) - 1) * (μ * s) := by
    rw [hB1]
    calc (H.adjMatrix ℝ *ᵥ fun v => (H.degree v : ℝ)) ⬝ᵥ y
        = ∑ v, (∑ w ∈ H.neighborFinset v, (H.degree w : ℝ)) * y v := by
          simp only [dotProduct, SimpleGraph.adjMatrix_mulVec_apply]
      _ ≤ ∑ v, (C + ((δ : ℝ) - 1) * H.degree v) * y v :=
          Finset.sum_le_sum fun v _ =>
            mul_le_mul_of_nonneg_right (sum_nbr_degree_le H δ hδ v) (hy0 v)
      _ = C * s + ((δ : ℝ) - 1) * ((fun v => (H.degree v : ℝ)) ⬝ᵥ y) := by
          simp only [dotProduct, add_mul, Finset.sum_add_distrib, Finset.mul_sum, hs_def,
            mul_assoc]
      _ = C * s + ((δ : ℝ) - 1) * (μ * s) := by rw [hdy]
  have h3 : (μ ^ 2 - ((δ : ℝ) - 1) * μ) * s ≤ C * s := by nlinarith [hkey, hle]
  exact le_of_mul_le_mul_right h3 hs

end HSF

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `E(v)`: number of vertices at even distance from `v` (`v` itself included). -/
noncomputable def evenCount (v : V) : ℕ :=
  (Finset.univ.filter fun u => Even (G.dist v u)).card

/-- `D(v)`: number of vertices at odd distance from `v`. -/
noncomputable def oddCount (v : V) : ℕ :=
  (Finset.univ.filter fun u => Odd (G.dist v u)).card

/-- `E(v)` with `v` itself excluded (alternative reading). -/
noncomputable def evenCountExcl (v : V) : ℕ :=
  (Finset.univ.filter fun u => u ≠ v ∧ Even (G.dist v u)).card

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem evenCount_add_oddCount (v : V) : evenCount G v + oddCount G v = Fintype.card V := by
  unfold evenCount oddCount
  rw [← Finset.card_univ,
    ← Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun u => Even (G.dist v u))]
  congr 2
  exact Finset.filter_congr fun u _ => Nat.not_even_iff_odd.symm

omit [DecidableRel G.Adj] in
theorem evenCountExcl_add_one (v : V) : evenCountExcl G v + 1 = evenCount G v := by
  unfold evenCountExcl evenCount
  have h : (Finset.univ.filter fun u => Even (G.dist v u)) =
      insert v (Finset.univ.filter fun u => u ≠ v ∧ Even (G.dist v u)) := by
    ext u
    by_cases h : u = v
    · subst h; simp
    · simp [h]
  rw [h, Finset.card_insert_of_notMem (by simp)]

/-- The odd-distance graph `P`: `u ∼ v` iff `d_G(u, v)` is odd. -/
def oddDistGraph : SimpleGraph V where
  Adj u v := Odd (G.dist u v)
  symm := ⟨fun u v h => by rw [SimpleGraph.dist_comm]; exact h⟩
  loopless := ⟨fun u h => by
    rw [SimpleGraph.dist_self] at h
    exact Nat.not_even_iff_odd.mpr h ⟨0, rfl⟩⟩

noncomputable instance : DecidableRel (oddDistGraph G).Adj := fun u v =>
  inferInstanceAs (Decidable (Odd (G.dist u v)))

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem le_oddDistGraph : G ≤ oddDistGraph G := fun u v h => by
  show Odd (G.dist u v)
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr h]
  exact odd_one

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem degree_oddDistGraph (v : V) : (oddDistGraph G).degree v = oddCount G v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  rfl

/-- The spectral part shared by both readings: every eigenvalue of `G` is at most the largest
eigenvalue `μ` of `P`, and `μ` satisfies the Hong–Shu–Fang inequality for `P`. -/
theorem spectral_step (i : V) (δ : ℕ) (hδ : ∀ v, δ ≤ oddCount G v) :
    ∃ μ : ℝ, eig G i ≤ μ ∧
      μ ^ 2 - ((δ : ℝ) - 1) * μ ≤
        2 * ((oddDistGraph G).edgeFinset.card : ℝ) - ((Fintype.card V : ℝ) - 1) * δ := by
  have hne : Nonempty V := ⟨i⟩
  obtain ⟨j₀, hj₀⟩ := Finite.exists_max (eig (oddDistGraph G))
  refine ⟨eig (oddDistGraph G) j₀, ?_, hsf (oddDistGraph G) δ
    (fun v => (degree_oddDistGraph G v).symm ▸ hδ v) hj₀ ⟨j₀, rfl⟩⟩
  obtain ⟨z, hz1, hz2⟩ := exists_unit_rayleigh (adjMatrix_isHermitian G) i
  have hw : (fun k => |z k|) ⬝ᵥ (fun k => |z k|) = 1 := by
    rw [← hz1]; simp only [dotProduct, abs_mul_abs_self]
  calc eig G i = z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) := hz2.symm
    _ ≤ (fun k => |z k|) ⬝ᵥ (G.adjMatrix ℝ *ᵥ fun k => |z k|) :=
        quad_le_quad_abs (adjMatrix_nonneg G) z
    _ ≤ (fun k => |z k|) ⬝ᵥ ((oddDistGraph G).adjMatrix ℝ *ᵥ fun k => |z k|) :=
        quad_mono (adjMatrix_mono (le_oddDistGraph G)) _ fun k => abs_nonneg _
    _ ≤ eig (oddDistGraph G) j₀ * ((fun k => |z k|) ⬝ᵥ (fun k => |z k|)) :=
        rayleigh_le _ hj₀ _
    _ = eig (oddDistGraph G) j₀ := by rw [hw, mul_one]

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem two_edges_oddDistGraph :
    2 * (oddDistGraph G).edgeFinset.card = ∑ v, oddCount G v := by
  rw [← (oddDistGraph G).sum_degrees_eq_twice_card_edges]
  exact Finset.sum_congr rfl fun v _ => degree_oddDistGraph G v

/-- **WoW 195.** For a connected graph with `Σ D ≤ Σ E`, every adjacency eigenvalue is at most
`max_v E(v)`. -/
theorem wow195 (_hconn : G.Connected) (hDE : ∑ v, oddCount G v ≤ ∑ v, evenCount G v)
    (i : V) : eig G i ≤ ((Finset.univ.sup (evenCount G) : ℕ) : ℝ) := by
  have hne : Nonempty V := ⟨i⟩
  obtain ⟨v₀, hv₀⟩ := Finite.exists_min (oddCount G)
  obtain ⟨μ, hle, hh⟩ := spectral_step G i (oddCount G v₀) hv₀
  have h2e := two_edges_oddDistGraph G
  have hED : ∑ v, oddCount G v + ∑ v, evenCount G v = Fintype.card V * Fintype.card V := by
    rw [← Finset.sum_add_distrib]
    have : ∀ v, oddCount G v + evenCount G v = Fintype.card V := fun v => by
      rw [add_comm]; exact evenCount_add_oddCount G v
    simp only [this, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hnδ : Fintype.card V * oddCount G v₀ ≤ ∑ v, oddCount G v := by
    calc Fintype.card V * oddCount G v₀ = ∑ _v : V, oddCount G v₀ := by simp
      _ ≤ ∑ v, oddCount G v := Finset.sum_le_sum fun v _ => hv₀ v
  have hn : 0 < Fintype.card V := Fintype.card_pos
  have h2δ : 2 * oddCount G v₀ ≤ Fintype.card V := by
    have : Fintype.card V * (2 * oddCount G v₀) ≤ Fintype.card V * Fintype.card V := by
      nlinarith
    exact Nat.le_of_mul_le_mul_left this hn
  -- move to ℝ
  have e4 : (4 * (oddDistGraph G).edgeFinset.card : ℝ) ≤
      (Fintype.card V : ℝ) * Fintype.card V := by
    have : 4 * (oddDistGraph G).edgeFinset.card ≤ Fintype.card V * Fintype.card V := by omega
    exact_mod_cast this
  have h2δ' : (2 * oddCount G v₀ : ℝ) ≤ Fintype.card V := by exact_mod_cast h2δ
  have hμ : μ ≤ (Fintype.card V : ℝ) - oddCount G v₀ := by
    by_contra hc
    push Not at hc
    have hpos : 0 < (μ - ((Fintype.card V : ℝ) - oddCount G v₀)) *
        (μ + ((Fintype.card V : ℝ) - oddCount G v₀) - ((oddCount G v₀ : ℝ) - 1)) :=
      mul_pos (by linarith) (by linarith)
    nlinarith [sq_nonneg ((Fintype.card V : ℝ) - 2 * oddCount G v₀)]
  have hE : (evenCount G v₀ : ℝ) = (Fintype.card V : ℝ) - oddCount G v₀ := by
    have h := evenCount_add_oddCount G v₀
    have h' : (evenCount G v₀ : ℝ) + oddCount G v₀ = Fintype.card V := by exact_mod_cast h
    linarith
  calc eig G i ≤ μ := hle
    _ ≤ (Fintype.card V : ℝ) - oddCount G v₀ := hμ
    _ = evenCount G v₀ := hE.symm
    _ ≤ ((Finset.univ.sup (evenCount G) : ℕ) : ℝ) := by
        exact_mod_cast Finset.le_sup (f := evenCount G) (Finset.mem_univ v₀)

/-- **WoW 195, reading with `v ∉ E(v)`.**  Hypothesis `Σ D ≤ Σ E'` and conclusion
`λ ≤ max E'`, where `E'(v) = E(v) − 1`. -/
theorem wow195_excl (_hconn : G.Connected)
    (hDE : ∑ v, oddCount G v ≤ ∑ v, evenCountExcl G v) (i : V) :
    eig G i ≤ ((Finset.univ.sup (evenCountExcl G) : ℕ) : ℝ) := by
  have hne : Nonempty V := ⟨i⟩
  obtain ⟨v₀, hv₀⟩ := Finite.exists_min (oddCount G)
  obtain ⟨μ, hle, hh⟩ := spectral_step G i (oddCount G v₀) hv₀
  have h2e := two_edges_oddDistGraph G
  have hsum : ∀ v, oddCount G v + evenCountExcl G v + 1 = Fintype.card V := fun v => by
    rw [add_assoc, evenCountExcl_add_one, add_comm]; exact evenCount_add_oddCount G v
  have hED : ∑ v, oddCount G v + ∑ v, evenCountExcl G v + Fintype.card V =
      Fintype.card V * Fintype.card V := by
    have : ∑ v, (oddCount G v + evenCountExcl G v + 1) = Fintype.card V * Fintype.card V := by
      simp only [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at this
    simpa using this
  have hnδ : Fintype.card V * oddCount G v₀ ≤ ∑ v, oddCount G v := by
    calc Fintype.card V * oddCount G v₀ = ∑ _v : V, oddCount G v₀ := by simp
      _ ≤ ∑ v, oddCount G v := Finset.sum_le_sum fun v _ => hv₀ v
  have hn : 0 < Fintype.card V := Fintype.card_pos
  have h2δ : 2 * oddCount G v₀ + 1 ≤ Fintype.card V := by
    have : Fintype.card V * (2 * oddCount G v₀ + 1) ≤ Fintype.card V * Fintype.card V := by
      nlinarith
    exact Nat.le_of_mul_le_mul_left this hn
  have e4 : (4 * (oddDistGraph G).edgeFinset.card : ℝ) + Fintype.card V ≤
      (Fintype.card V : ℝ) * Fintype.card V := by
    have : 4 * (oddDistGraph G).edgeFinset.card + Fintype.card V ≤
        Fintype.card V * Fintype.card V := by omega
    exact_mod_cast this
  have h2δ' : (2 * oddCount G v₀ + 1 : ℝ) ≤ Fintype.card V := by exact_mod_cast h2δ
  have hμ : μ ≤ (Fintype.card V : ℝ) - 1 - oddCount G v₀ := by
    by_contra hc
    push Not at hc
    have hpos : 0 < (μ - ((Fintype.card V : ℝ) - 1 - oddCount G v₀)) *
        (μ + ((Fintype.card V : ℝ) - 1 - oddCount G v₀) - ((oddCount G v₀ : ℝ) - 1)) :=
      mul_pos (by linarith) (by linarith)
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (Fintype.card V : ℝ) - 2 * oddCount G v₀)
      (by linarith : (0 : ℝ) ≤ (Fintype.card V : ℝ) - 2 * oddCount G v₀ - 1)]
  have hE : (evenCountExcl G v₀ : ℝ) = (Fintype.card V : ℝ) - 1 - oddCount G v₀ := by
    have h' : (oddCount G v₀ : ℝ) + evenCountExcl G v₀ + 1 = Fintype.card V := by
      exact_mod_cast hsum v₀
    linarith
  calc eig G i ≤ μ := hle
    _ ≤ (Fintype.card V : ℝ) - 1 - oddCount G v₀ := hμ
    _ = evenCountExcl G v₀ := hE.symm
    _ ≤ ((Finset.univ.sup (evenCountExcl G) : ℕ) : ℝ) := by
        exact_mod_cast Finset.le_sup (f := evenCountExcl G) (Finset.mem_univ v₀)

end Graffiti
