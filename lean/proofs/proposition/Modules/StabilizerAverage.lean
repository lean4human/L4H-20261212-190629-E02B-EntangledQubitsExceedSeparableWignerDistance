import Target

open scoped BigOperators ComplexOrder
open WignerMaximum Matrix

noncomputable def stabAverage {n : ℕ} (S : Subgroup (Matrix.unitaryGroup (BasisIndex n) ℂ)) [Fintype S] : StateMatrix n :=
  (Fintype.card S : ℂ)⁻¹ • ∑ g : S, (g.val.val : StateMatrix n)

lemma stabAverage_fixed {n : ℕ} (S : Subgroup (Matrix.unitaryGroup (BasisIndex n) ℂ)) [Fintype S] (h : S) :
    (h.val.val : StateMatrix n)*stabAverage S=stabAverage S := by
  classical
  unfold stabAverage
  rw [Matrix.mul_smul, Finset.mul_sum]
  congr 1
  let e : S ≃ S := Equiv.mulLeft h
  exact Fintype.sum_equiv e (fun g=>(h.val.val : StateMatrix n)*(g.val.val : StateMatrix n))
    (fun g=>(g.val.val : StateMatrix n)) (fun _=>rfl)

lemma stabAverage_fixes {n : ℕ} (S : Subgroup (Matrix.unitaryGroup (BasisIndex n) ℂ)) [Fintype S]
    (ψ : BasisIndex n→ℂ) (hψ : ∀ g : S,(g.val.val : StateMatrix n)*ᵥψ=ψ) :
    stabAverage S *ᵥψ=ψ := by
  classical
  unfold stabAverage
  rw [Matrix.smul_mulVec, Matrix.sum_mulVec]
  simp_rw [hψ]
  have hcard : (Fintype.card S : ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  funext i
  simp [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, ← mul_assoc, hcard]

lemma stabAverage_hermitian {n : ℕ} (S : Subgroup (Matrix.unitaryGroup (BasisIndex n) ℂ)) [Fintype S] :
    (stabAverage S).IsHermitian := by
  classical
  unfold Matrix.IsHermitian stabAverage
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  congr 1
  · simp
  let e : S ≃ S := Equiv.inv S
  exact Fintype.sum_equiv e (fun g=>(g.val.val : StateMatrix n)ᴴ)
    (fun g=>(g.val.val : StateMatrix n)) (fun _=>rfl)

lemma stabAverage_eq_rankOne {n : ℕ} (S : Subgroup (Matrix.unitaryGroup (BasisIndex n) ℂ)) [Fintype S]
    (ψ : BasisIndex n→ℂ) (hnorm : (∑ i,‖ψ i‖^2)=1)
    (hline : ∀ v : BasisIndex n→ℂ, (∀ g : S, (g.val.val : StateMatrix n)*ᵥv=v) ↔ ∃ c : ℂ,v=c • ψ) :
    stabAverage S=Matrix.vecMulVec ψ (star ψ) := by
  classical
  let P := stabAverage S
  have hψ : ∀ g : S,(g.val.val : StateMatrix n)*ᵥψ=ψ := (hline ψ).mpr ⟨1,by simp⟩
  have hfix : P*ᵥψ=ψ := stabAverage_fixes S ψ hψ
  have hHerm : P.IsHermitian := stabAverage_hermitian S
  have hcol (j : BasisIndex n) : ∃ c : ℂ,(fun i=>P i j)=c • ψ := by
    apply (hline _).mp
    intro g
    funext i
    have hh := congrArg (fun M : StateMatrix n => M i j) (stabAverage_fixed S g)
    exact hh
  have hs : (∑ i,star (ψ i)*ψ i)=1 := by
    apply Complex.ext
    · rw [Complex.re_sum]
      convert hnorm using 1
      apply Finset.sum_congr rfl
      intro i hi
      simp [Complex.mul_re,Complex.sq_norm,Complex.normSq_apply]
    · rw [Complex.im_sum]
      apply Finset.sum_eq_zero
      intro i hi
      simp [Complex.mul_im]
      ring
  ext i j
  obtain ⟨c,hc⟩ := hcol j
  have hij (k : BasisIndex n) : P k j=c*ψ k := congrFun hc k
  have hstar : ∀ k, P j k=star (P k j) := fun k=>(hHerm.apply j k).symm
  have hc' : ψ j=star c := by
    calc
      ψ j = ∑ k,P j k*ψ k := (congrFun hfix j).symm
      _ = ∑ k,star c*(star (ψ k)*ψ k) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [hstar,hij,star_mul]
        ring
      _ = star c := by rw [← Finset.mul_sum,hs,mul_one]
  have hce : c=star (ψ j) := by rw [hc',star_star]
  simp [Matrix.vecMulVec_apply,Pi.star_apply,show stabAverage S i j=P i j from rfl,hij,hce,mul_comm]
