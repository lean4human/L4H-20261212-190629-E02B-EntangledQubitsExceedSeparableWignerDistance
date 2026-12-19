import Target

open scoped BigOperators

namespace WignerMaximum

private noncomputable def pairing {ι : Type*} [Fintype ι]
    (weight : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun u := ∑ i, weight i * u i
  map_add' a b := by
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' a b := by
    simp [← Finset.mul_sum, mul_left_comm]

private lemma pairing_closed_bound {ι : Type*} [Fintype ι]
    {atoms : Set (ι → ℝ)} {weight : ι → ℝ} {limit : ℝ}
    (h : ∀ a ∈ atoms, pairing weight a ≤ limit) :
    ∀ a ∈ convexHull ℝ atoms, pairing weight a ≤ limit := by
  intro a member
  have incl : atoms ⊆ (pairing weight) ⁻¹' Set.Iic limit := h
  exact (convexHull_min incl ((convex_Iic limit).linear_preimage (pairing weight))) member

/-- A coefficient vector bounded by (H) yields a distance lower bound from
its excess over the values attained on the free generators. -/
theorem distance_of_pairing_bound {n : ℕ} (ρ : StateMatrix n)
    (weight : (Fin n → PhasePoint) → ℝ) {H excess : ℝ}
    (Hpos : 0 < H)
    (weightsBounded : ∀ i, |weight i| ≤ H)
    (stabilizers : (Stab n).Nonempty)
    (supportBound : ∀ σ ∈ Stab n,
      excess ≤ ∑ i, weight i * (Wigner ρ i - Wigner σ i)) :
    excess / H ≤ distance ρ := by
  let x := Wigner ρ
  have atAtoms : ∀ y ∈ Wigner '' Stab n, pairing weight y ≤ pairing weight x - excess := by
    rintro y ⟨σ, σfree, rfl⟩
    have h := supportBound σ σfree
    simp only [mul_sub, Finset.sum_sub_distrib] at h
    change pairing weight (Wigner σ) ≤ pairing weight x - excess
    exact le_sub_comm.mp h
  have freeNonempty : (Wfree n).Nonempty :=
    (stabilizers.image Wigner).mono (subset_convexHull ℝ _)
  change excess / H ≤ Metric.infDist (WithLp.toLp 1 x) (WithLp.toLp 1 '' Wfree n)
  apply (Metric.le_infDist (freeNonempty.image (WithLp.toLp 1))).mpr
  rintro _ ⟨y, yfree, rfl⟩
  have atFree := pairing_closed_bound atAtoms y yfree
  have excessBound : excess ≤ ∑ i, weight i * (x i - y i) := by
    have h := le_sub_comm.mp atFree
    simpa [pairing, mul_sub, Finset.sum_sub_distrib] using h
  have triangle :
      (∑ i, weight i * (x i - y i)) ≤ H * ∑ i, |x i - y i| := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    calc
      weight i * (x i - y i) ≤ |weight i * (x i - y i)| := le_abs_self _
      _ = |weight i| * |x i - y i| := abs_mul _ _
      _ ≤ H * |x i - y i| := mul_le_mul_of_nonneg_right (weightsBounded i) (abs_nonneg _)
  apply (div_le_iff₀ Hpos).mpr
  rw [PiLp.dist_eq_of_L1, mul_comm]
  simpa only [WithLp.ofLp_toLp, Real.dist_eq] using excessBound.trans triangle

end WignerMaximum
