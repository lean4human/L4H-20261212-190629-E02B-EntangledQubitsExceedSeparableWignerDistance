import Target

open scoped BigOperators ComplexOrder MatrixOrder
open WignerMaximum Matrix

lemma single_frame_kernel (x y u v : Fin 2) :
    (∑ p : PhasePoint,phasePoint p y x*phasePoint p u v) = if x=u ∧ y=v then (2:ℂ) else 0 := by
  rw [Fintype.sum_prod_type]
  fin_cases x <;> fin_cases y <;> fin_cases u <;> fin_cases v <;>
    apply Complex.ext <;>
    norm_num [Fin.sum_univ_two,phasePoint,pauliMatrix,pauliX,pauliZ,Matrix.mul_apply,Matrix.one_apply,
      Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
      Complex.div_re,Complex.div_im,Complex.normSq,Complex.smul_re,Complex.smul_im]

lemma tensor_frame_kernel {n : ℕ} (x y u v : BasisIndex n) :
    (∑ p : Fin n→PhasePoint,
       tensor (fun k=>phasePoint (p k)) y x * tensor (fun k=>phasePoint (p k)) u v) =
      if x=u ∧ y=v then (2:ℂ)^n else 0 := by
  classical
  change (∑ p : Fin n→PhasePoint,(∏ k,phasePoint (p k) (y k) (x k))*(∏ k,phasePoint (p k) (u k) (v k))) = _
  simp_rw [← Finset.prod_mul_distrib]
  let f (k : Fin n) (p : PhasePoint) : ℂ := phasePoint p (y k) (x k)*phasePoint p (u k) (v k)
  change (∑ p : Fin n→PhasePoint,∏ k,f k (p k)) = _
  rw [← Fintype.prod_sum f]
  simp_rw [f,single_frame_kernel]
  by_cases h : x=u ∧ y=v
  · rcases h with ⟨rfl,rfl⟩; simp
  · rw [if_neg h]
    have hbad : ∃ k : Fin n, ¬(x k=u k ∧ y k=v k) := by
      by_contra hn
      push_neg at hn
      exact h ⟨funext (fun k=>(hn k).1),funext (fun k=>(hn k).2)⟩
    obtain ⟨k,hk⟩ := hbad
    exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)

lemma frame_expansion {n : ℕ} (R : StateMatrix n) :
    (∑ p : Fin n→PhasePoint,
      (R*tensor (fun k=>phasePoint (p k))).trace • tensor (fun k=>phasePoint (p k))) = (2:ℂ)^n • R := by
  classical
  ext u v
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  change (∑ p : Fin n→PhasePoint,(∑ x,∑ y,R x y*tensor (fun k=>phasePoint (p k)) y x)*tensor (fun k=>phasePoint (p k)) u v) = _
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Eq.trans (Finset.sum_congr rfl (fun x _=>by rw [Finset.sum_comm]))
  simp_rw [mul_assoc, ← Finset.mul_sum, tensor_frame_kernel]
  simp only [mul_ite, mul_zero]
  calc
    _ = ∑ x,if x=u then R x v*(2:ℂ)^n else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      by_cases h : x=u
      · simp [h]
      · simp [h]
    _ = _ := by simp [mul_comm]

lemma frame_pairing {n : ℕ} (R S : StateMatrix n)
    (hreal : ∀ p : Fin n→PhasePoint, ((R*tensor (fun k=>phasePoint (p k))).trace).im=0) :
    (∑ p : Fin n→PhasePoint,(R*tensor (fun k=>phasePoint (p k))).trace.re*Wigner S p)=(R*S).trace.re := by
  classical
  have h := congrArg (fun M : StateMatrix n=>(M*S).trace) (frame_expansion R)
  simp only [Finset.sum_mul, Matrix.smul_mul, Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul] at h
  have hr := congrArg Complex.re h
  simp only [Complex.re_sum, Complex.mul_re, hreal, zero_mul, sub_zero] at hr
  have htwo : (2:ℂ)^n = Complex.ofReal ((2:ℝ)^n) := by
    rw [Complex.ofReal_pow]; norm_num
  have htr : ((2:ℂ)^n).re=(2:ℝ)^n := by rw [htwo]; exact Complex.ofReal_re _
  have hti : ((2:ℂ)^n).im=0 := by rw [htwo]; exact Complex.ofReal_im _
  simp only [htr,hti,zero_mul,sub_zero] at hr
  simp_rw [Wigner, ← mul_div_assoc]
  rw [← Finset.sum_div]
  apply (div_eq_iff (pow_ne_zero _ (by norm_num))).mpr
  rw [mul_comm]
  calc
    _ = ∑ p : Fin n→PhasePoint,(R*tensor (fun k=>phasePoint (p k))).trace.re * ((tensor (fun k=>phasePoint (p k)))*S).trace.re := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [Matrix.trace_mul_comm S]
    _ = _ := hr
