import Target

open scoped BigOperators ComplexOrder MatrixOrder
open WignerMaximum Matrix

abbrev BitPair := Fin 2 → Fin 2

def pairOf {A : Type*} (a b : A) : Fin 2 → A := fun i => if i=0 then a else b

theorem pairOf_zero {A : Type*} (a b : A) : pairOf a b 0 = a := rfl
theorem pairOf_one {A : Type*} (a b : A) : pairOf a b 1 = b := rfl

def pairEquiv (A : Type*) : (Fin 2→A) ≃ A×A where
  toFun f := (f 0,f 1)
  invFun p := pairOf p.1 p.2
  left_inv f := by funext i; fin_cases i <;> rfl
  right_inv p := by cases p; rfl

theorem sum_pair {A R : Type*} [Fintype A] [AddCommMonoid R] (f : (Fin 2→A)→R) :
    (∑ x,f x) = ∑ a, ∑ b, f (pairOf a b) := by
  classical
  calc
    (∑ x,f x) = ∑ p : A×A, f (pairOf p.1 p.2) :=
      Fintype.sum_equiv (pairEquiv A) f (fun p=>f (pairOf p.1 p.2)) (fun x=>congrArg f ((pairEquiv A).left_inv x).symm)
    _ = _ := Fintype.sum_prod_type _

lemma sum_bitpair {R : Type*} [AddCommMonoid R] (f : BitPair→R) :
    (∑ x,f x)=f (pairOf 0 0)+f (pairOf 0 1)+(f (pairOf 1 0)+f (pairOf 1 1)) := by
  rw [sum_pair]; simp only [Fin.sum_univ_two]

def blockV (x : BitPair) : ℂ :=
  if x 0=0 then if x 1=0 then 1 else 50 else if x 1=0 then -50 else 0

noncomputable def blockR : StateMatrix 2 :=
  (1/5001 : ℂ) • Matrix.vecMulVec blockV (star blockV)

lemma blockV_norm : (∑ x : BitPair, ‖blockV x‖^2)=5001 := by
  rw [sum_pair]; norm_num [Fin.sum_univ_two,blockV,pairOf]

lemma blockR_psd : blockR.PosSemidef := by
  unfold blockR
  exact (Matrix.posSemidef_vecMulVec_self_star blockV).smul (by norm_num [Complex.nonneg_iff,Complex.div_re,Complex.div_im,Complex.normSq] : 0≤(1/5001:ℂ))

lemma blockR_trace : blockR.trace=1 := by
  unfold blockR
  rw [Matrix.trace_smul, Matrix.trace_vecMulVec]
  unfold dotProduct
  rw [sum_pair]; norm_num [Fin.sum_univ_two,blockV,pairOf, Pi.star_apply, smul_eq_mul, map_ofNat]

lemma block_expectation (M : StateMatrix 2) : (blockR*M).trace =
    (∑ x,∑ y,blockV x*star (blockV y)*M y x)/5001 := by
  change (∑ x, ∑ y, blockR x y * M y x) = _
  rw [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y hy
  simp only [blockR, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul]
  ring

private lemma phase_real_00 (q : PhasePoint) :
    ((blockR*tensor (fun k=>phasePoint (pairOf (0,0) q k))).trace).im=0 := by
  simp only [block_expectation,sum_bitpair]
  rcases q with ⟨c,d⟩
  fin_cases c <;> fin_cases d <;>
    norm_num [Fin.sum_univ_two, Fin.prod_univ_two, blockV, pairOf, pairEquiv, tensor, phasePoint, pauliMatrix, pauliX, pauliZ, Matrix.mul_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.normSq, Complex.smul_re, Complex.smul_im]

private lemma phase_real_01 (q : PhasePoint) :
    ((blockR*tensor (fun k=>phasePoint (pairOf (0,1) q k))).trace).im=0 := by
  simp only [block_expectation,sum_bitpair]
  rcases q with ⟨c,d⟩
  fin_cases c <;> fin_cases d <;>
    norm_num [Fin.sum_univ_two, Fin.prod_univ_two, blockV, pairOf, pairEquiv, tensor, phasePoint, pauliMatrix, pauliX, pauliZ, Matrix.mul_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.normSq, Complex.smul_re, Complex.smul_im]

private lemma phase_real_10 (q : PhasePoint) :
    ((blockR*tensor (fun k=>phasePoint (pairOf (1,0) q k))).trace).im=0 := by
  simp only [block_expectation,sum_bitpair]
  rcases q with ⟨c,d⟩
  fin_cases c <;> fin_cases d <;>
    norm_num [Fin.sum_univ_two, Fin.prod_univ_two, blockV, pairOf, pairEquiv, tensor, phasePoint, pauliMatrix, pauliX, pauliZ, Matrix.mul_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.normSq, Complex.smul_re, Complex.smul_im]

private lemma phase_real_11 (q : PhasePoint) :
    ((blockR*tensor (fun k=>phasePoint (pairOf (1,1) q k))).trace).im=0 := by
  simp only [block_expectation,sum_bitpair]
  rcases q with ⟨c,d⟩
  fin_cases c <;> fin_cases d <;>
    norm_num [Fin.sum_univ_two, Fin.prod_univ_two, blockV, pairOf, pairEquiv, tensor, phasePoint, pauliMatrix, pauliX, pauliZ, Matrix.mul_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.normSq, Complex.smul_re, Complex.smul_im]

lemma block_phase_real (p : Fin 2→PhasePoint) :
    ((blockR*tensor (fun k=>phasePoint (p k))).trace).im=0 := by
  obtain ⟨⟨⟨a,b⟩,q⟩,rfl⟩ := (pairEquiv PhasePoint).symm.surjective p
  fin_cases a <;> fin_cases b
  · exact phase_real_00 q
  · exact phase_real_01 q
  · exact phase_real_10 q
  · exact phase_real_11 q

private lemma phase_bound_00 (q : PhasePoint) :
    ‖(blockR*tensor (fun k=>phasePoint (pairOf (0,0) q k))).trace‖ ≤ (2601/5001:ℝ) := by
  rw [← Complex.abs_re_eq_norm.mpr (block_phase_real (pairOf (0,0) q))]
  simp only [block_expectation,sum_bitpair]
  rcases q with ⟨c,d⟩
  fin_cases c <;> fin_cases d <;>
    norm_num [Fin.sum_univ_two, Fin.prod_univ_two, blockV, pairOf, pairEquiv, tensor, phasePoint, pauliMatrix, pauliX, pauliZ, Matrix.mul_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.normSq, Complex.smul_re, Complex.smul_im]

private lemma phase_bound_01 (q : PhasePoint) :
    ‖(blockR*tensor (fun k=>phasePoint (pairOf (0,1) q k))).trace‖ ≤ (2601/5001:ℝ) := by
  rw [← Complex.abs_re_eq_norm.mpr (block_phase_real (pairOf (0,1) q))]
  simp only [block_expectation,sum_bitpair]
  rcases q with ⟨c,d⟩
  fin_cases c <;> fin_cases d <;>
    norm_num [Fin.sum_univ_two, Fin.prod_univ_two, blockV, pairOf, pairEquiv, tensor, phasePoint, pauliMatrix, pauliX, pauliZ, Matrix.mul_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.normSq, Complex.smul_re, Complex.smul_im]

private lemma phase_bound_10 (q : PhasePoint) :
    ‖(blockR*tensor (fun k=>phasePoint (pairOf (1,0) q k))).trace‖ ≤ (2601/5001:ℝ) := by
  rw [← Complex.abs_re_eq_norm.mpr (block_phase_real (pairOf (1,0) q))]
  simp only [block_expectation,sum_bitpair]
  rcases q with ⟨c,d⟩
  fin_cases c <;> fin_cases d <;>
    norm_num [Fin.sum_univ_two, Fin.prod_univ_two, blockV, pairOf, pairEquiv, tensor, phasePoint, pauliMatrix, pauliX, pauliZ, Matrix.mul_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.normSq, Complex.smul_re, Complex.smul_im]

private lemma phase_bound_11 (q : PhasePoint) :
    ‖(blockR*tensor (fun k=>phasePoint (pairOf (1,1) q k))).trace‖ ≤ (2601/5001:ℝ) := by
  rw [← Complex.abs_re_eq_norm.mpr (block_phase_real (pairOf (1,1) q))]
  simp only [block_expectation,sum_bitpair]
  rcases q with ⟨c,d⟩
  fin_cases c <;> fin_cases d <;>
    norm_num [Fin.sum_univ_two, Fin.prod_univ_two, blockV, pairOf, pairEquiv, tensor, phasePoint, pauliMatrix, pauliX, pauliZ, Matrix.mul_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, Complex.normSq, Complex.smul_re, Complex.smul_im]

lemma block_phase_bound (p : Fin 2→PhasePoint) :
    ‖(blockR*tensor (fun k=>phasePoint (p k))).trace‖≤(2601/5001:ℝ) := by
  obtain ⟨⟨⟨a,b⟩,q⟩,rfl⟩ := (pairEquiv PhasePoint).symm.surjective p
  fin_cases a <;> fin_cases b
  · exact phase_bound_00 q
  · exact phase_bound_01 q
  · exact phase_bound_10 q
  · exact phase_bound_11 q

lemma block_trace_self : (blockR*blockR).trace=1 := by
  simp only [block_expectation,sum_bitpair]
  norm_num [blockR,blockV,pairOf,Matrix.vecMulVec_apply,Matrix.smul_apply,Pi.star_apply,smul_eq_mul,map_ofNat]

lemma block_pauli_real (p : Fin 2→WignerMaximum.Pauli) :
    ((blockR*tensor (fun k=>pauliMatrix (p k))).trace).im=0 := by
  simp only [block_expectation,sum_bitpair]
  obtain ⟨⟨a,b⟩,rfl⟩ := (pairEquiv WignerMaximum.Pauli).symm.surjective p
  cases a <;> cases b <;>
    norm_num [Fin.sum_univ_two,Fin.prod_univ_two,blockV,pairOf,pairEquiv,tensor,pauliMatrix,pauliX,pauliZ,
      Matrix.mul_apply,Matrix.one_apply,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,Complex.mul_re,Complex.mul_im,
      Complex.add_re,Complex.add_im,Complex.div_im,Complex.normSq,Complex.smul_re,Complex.smul_im]

lemma block_pauli_bound (p : Fin 2→WignerMaximum.Pauli) (h : ∃ i,p i≠WignerMaximum.Pauli.I) :
    ‖(blockR*tensor (fun k=>pauliMatrix (p k))).trace‖≤(5000/5001:ℝ) := by
  rw [← Complex.abs_re_eq_norm.mpr (block_pauli_real p)]
  simp only [block_expectation,sum_bitpair]
  obtain ⟨⟨a,b⟩,rfl⟩ := (pairEquiv WignerMaximum.Pauli).symm.surjective p
  cases a <;> cases b <;>
    norm_num [Fin.sum_univ_two,Fin.prod_univ_two,blockV,pairOf,pairEquiv,tensor,pauliMatrix,pauliX,pauliZ,
      Matrix.mul_apply,Matrix.one_apply,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,Complex.mul_re,Complex.mul_im,
      Complex.add_re,Complex.add_im,Complex.div_re,Complex.normSq,Complex.smul_re,Complex.smul_im] at *
