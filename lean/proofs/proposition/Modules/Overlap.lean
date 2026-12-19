import BlockPower
import StabilizerAverage

open scoped BigOperators ComplexOrder MatrixOrder
open WignerMaximum Matrix

lemma subgroup_pauli_bound (m : ℕ) (S : Subgroup (Matrix.unitaryGroup (BasisIndex (m*2)) ℂ))
    (ψ : BasisIndex (m*2)→ℂ) (hnorm : (∑ i,‖ψ i‖^2)=1)
    (hψ : ∀ g : S,(g.val.val : StateMatrix (m*2))*ᵥψ=ψ)
    (hpauli : ∀ g : S,(g.val.val : StateMatrix (m*2))∈pauliGroup (m*2))
    (g : S) (hg : g≠1) : ‖(powerR m*(g.val.val : StateMatrix (m*2))).trace‖ ≤ (5000/5001:ℝ) := by
  classical
  obtain ⟨c,hc,word,hw⟩ := hpauli g
  have hnormc : ‖c‖=1 := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hc
    rcases hc with rfl|rfl|rfl|rfl <;> simp
  have hword : ∃ j,word j≠WignerMaximum.Pauli.I := by
    by_contra hnot
    push_neg at hnot
    have he : (g.val.val : StateMatrix (m*2))=c • 1 := by
      rw [hw]; simp_rw [hnot,pauliMatrix]; rw [tensor_identity]
    have hfix := hψ g
    rw [he,Matrix.smul_mulVec,Matrix.one_mulVec] at hfix
    have hnonzero : ∃ i,ψ i≠0 := by
      by_contra hh;push_neg at hh
      simp [hh] at hnorm
    obtain ⟨i,hi⟩ := hnonzero
    have hci : c*ψ i=ψ i := congrFun hfix i
    have hc1 : c=1 := mul_right_cancel₀ hi (hci.trans (one_mul _).symm)
    apply hg
    apply Subtype.ext
    apply Subtype.ext
    simpa [hc1] using he
  rw [hw, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,norm_mul,hnormc,one_mul]
  exact pauli_power_bound m word hword

lemma stabilizer_overlap (m : ℕ) (hm : 1 ≤ m) (σ : StateMatrix (m*2)) (hσ : σ ∈ Stab (m*2)) :
    (powerR m*σ).trace.re ≤ (1+(5000/5001:ℝ))/2 := by
  classical
  rcases hσ with ⟨S,ψ,hpauli,hcard,_,hnorm,hline,rfl⟩
  have hfin : Finite S := by
    exact Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  letI : Fintype S := Fintype.ofFinite S
  have hN : Fintype.card S=2^(m*2) := by rw [← Nat.card_eq_fintype_card]; exact hcard
  have hN2 : 2 ≤ Fintype.card S := by
    rw [hN]
    calc
      2 = 2^1 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have hψ : ∀ g : S,(g.val.val : StateMatrix (m*2))*ᵥψ=ψ := (hline ψ).mpr ⟨1,by simp⟩
  rw [← stabAverage_eq_rankOne S ψ hnorm hline]
  unfold stabAverage
  rw [Matrix.mul_smul,Finset.mul_sum,Matrix.trace_smul,Matrix.trace_sum,smul_eq_mul]
  have hcast : (Fintype.card S : ℂ)⁻¹ = Complex.ofReal ((Fintype.card S : ℝ)⁻¹) := by
    rw [Complex.ofReal_inv,Complex.ofReal_natCast]
  rw [hcast,Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.re_sum]
  have hbound : (∑ g : S,(powerR m*(g.val.val : StateMatrix (m*2))).trace.re) ≤
      1+(Fintype.card S-1:ℝ)*(5000/5001:ℝ) := by
    let f : S→ℝ := fun g=>if g=1 then 1 else 5000/5001
    calc
      _ ≤ ∑ g,f g := by
        apply Finset.sum_le_sum
        intro g hg
        by_cases he : g=1
        · subst g; simp [f,powerR_trace]
        · simp only [f,if_neg he]
          exact (Complex.re_le_norm _).trans (subgroup_pauli_bound m S ψ hnorm hψ hpauli g he)
      _ = _ := by
        simp only [f, Finset.sum_ite, Finset.filter_eq', Finset.mem_univ, if_true,Finset.sum_singleton]
        have he : (Finset.univ.filter (fun x : S=>¬ x=1))=Finset.univ.erase 1 := by
          ext x; simp
        rw [he,Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]
        norm_num [Nat.cast_sub (by omega : 1 ≤ Fintype.card S)]
  have hNpos : (0:ℝ)<Fintype.card S := by exact_mod_cast (by omega : 0<Fintype.card S)
  have hnreal : (2:ℝ)≤Fintype.card S := by exact_mod_cast hN2
  calc
    _ ≤ (Fintype.card S : ℝ)⁻¹*(1+(Fintype.card S-1:ℝ)*(5000/5001:ℝ)) := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hNpos.le)
    _ ≤ _ := by
      rw [inv_mul_eq_div]
      apply (div_le_iff₀ hNpos).mpr
      try nlinarith
