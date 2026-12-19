import Block
import TensorBlocks

open scoped BigOperators ComplexOrder MatrixOrder
open WignerMaximum Matrix

noncomputable def powerR (m : ℕ) : StateMatrix (m*2) := blockTensor (fun _ : Fin m=>blockR)

lemma powerR_trace (m : ℕ) : (powerR m).trace=1 := by
  unfold powerR
  rw [blockTensor_trace]
  simp [blockR_trace]

lemma powerR_trace_self (m : ℕ) : (powerR m*powerR m).trace=1 := by
  unfold powerR
  rw [blockTensor_mul,blockTensor_trace]
  simp [block_trace_self]

lemma powerR_pos (m : ℕ) : (powerR m).PosSemidef := by
  classical
  let v : BasisIndex (m*2)→ℂ := fun x=>∏ k : Fin m,blockV (regroupEquiv m (Fin 2) x k)
  have h : powerR m = (1/5001:ℂ)^m • Matrix.vecMulVec v (star v) := by
    ext x y
    change (∏ k : Fin m,blockR (regroupEquiv m (Fin 2) x k) (regroupEquiv m (Fin 2) y k))=_
    simp only [blockR, Matrix.smul_apply, Matrix.vecMulVec_apply,Pi.star_apply,smul_eq_mul]
    rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib]
    simp [v,star_prod, Finset.prod_const, mul_assoc]
  rw [h]
  apply (Matrix.posSemidef_vecMulVec_self_star v).smul
  apply pow_nonneg
  norm_num [Complex.nonneg_iff,Complex.div_re,Complex.div_im,Complex.normSq]

lemma powerR_trace_tensor (m : ℕ) (F : Fin (m*2)→QubitMatrix) :
    (powerR m*tensor F).trace=∏ k : Fin m,(blockR*tensor (fun j=>F (finProdFinEquiv (k,j)))).trace := by
  unfold powerR
  rw [blockTensor_tensor,blockTensor_mul,blockTensor_trace]

lemma phase_power_bound (m : ℕ) (α : Fin (m*2)→PhasePoint) :
    ‖(powerR m*tensor (fun k=>phasePoint (α k))).trace‖ ≤ (2601/5001:ℝ)^m := by
  rw [powerR_trace_tensor, norm_prod]
  calc
    _ ≤ ∏ _ : Fin m,(2601/5001:ℝ) := Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _) (fun k _=>block_phase_bound (fun j=>α (finProdFinEquiv (k,j))))
    _ = _ := by simp [← div_pow]

lemma tensor_identity {n : ℕ} : tensor (fun _ : Fin n=>(1:QubitMatrix))=(1:StateMatrix n) := by
  classical
  ext x y
  change (∏ k : Fin n,(1:QubitMatrix) (x k) (y k))=(1:StateMatrix n) x y
  by_cases h : x=y
  · subst y; simp
  · rw [Matrix.one_apply,if_neg h]
    have hbad : ∃ k,x k≠y k := by
      by_contra hn
      push_neg at hn
      exact h (funext hn)
    obtain ⟨k,hk⟩ := hbad
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [Matrix.one_apply,hk])

lemma block_pauli_any (p : Fin 2→WignerMaximum.Pauli) :
    ‖(blockR*tensor (fun k=>pauliMatrix (p k))).trace‖ ≤ 1 := by
  by_cases h : ∃ i,p i≠WignerMaximum.Pauli.I
  · exact (block_pauli_bound p h).trans (by norm_num)
  · push_neg at h
    simp_rw [h, pauliMatrix]
    rw [tensor_identity,mul_one,blockR_trace]
    simp

lemma pauli_power_bound (m : ℕ) (word : Fin (m*2)→WignerMaximum.Pauli)
    (h : ∃ j,word j≠WignerMaximum.Pauli.I) :
    ‖(powerR m*tensor (fun k=>pauliMatrix (word k))).trace‖≤(5000/5001:ℝ) := by
  classical
  obtain ⟨j,hj⟩ := h
  obtain ⟨⟨k,l⟩,rfl⟩ := (finProdFinEquiv : Fin m×Fin 2 ≃ Fin (m*2)).surjective j
  rw [powerR_trace_tensor,norm_prod]
  let f : Fin m→ℝ := fun b=>‖(blockR*tensor (fun j=>pauliMatrix (word (finProdFinEquiv (b,j))))).trace‖
  change (∏ b,f b)≤_
  calc
    _ ≤ ∏ b : Fin m, if b=k then (5000/5001:ℝ) else 1 := by
      apply Finset.prod_le_prod₀ (fun b _=>norm_nonneg _)
      intro b hb
      by_cases eq : b=k
      · subst b; simp only [if_pos rfl]; exact block_pauli_bound _ ⟨l,hj⟩
      · simp only [if_neg eq]; exact block_pauli_any _
    _ = _ := by simp

lemma power_phase_real (m : ℕ) (α : Fin (m*2)→PhasePoint) :
    ((powerR m*tensor (fun k=>phasePoint (α k))).trace).im=0 := by
  rw [powerR_trace_tensor]
  have h (k : Fin m) : (blockR*tensor (fun j=>phasePoint (α (finProdFinEquiv (k,j))))).trace =
    (((blockR*tensor (fun j=>phasePoint (α (finProdFinEquiv (k,j))))).trace).re : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using block_phase_real (fun j=>α (finProdFinEquiv (k,j)))
  let f : Fin m→ℂ := fun k=>(blockR*tensor (fun j=>phasePoint (α (finProdFinEquiv (k,j))))).trace
  change (∏ k,f k).im=0
  have hp : (∏ k,f k) = ∏ k,((f k).re : ℂ) := Finset.prod_congr rfl (fun k _=>h k)
  rw [hp, ← Complex.ofReal_prod]
  exact Complex.ofReal_im _
