import BlockPower

open scoped BigOperators ComplexOrder MatrixOrder Kronecker
open WignerMaximum Matrix

lemma two_factor_minor (A B : QubitMatrix) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A 0 0*B 0 0).re+(A 1 1*B 1 1).re+2*(A 0 1*B 1 0).re := by
  let M := A ⊗ₖ Bᵀ
  have hp : M.PosSemidef := hA.kronecker hB.transpose
  let x : Fin 2×Fin 2→ℂ := fun p=>if p.1=p.2 then 1 else 0
  have h := hp.dotProduct_mulVec_nonneg x
  have hre := (Complex.nonneg_iff.mp h).1
  simp only [dotProduct,Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, x, Pi.star_apply] at hre
  simp only [M, Matrix.kronecker_apply, Matrix.transpose_apply] at hre
  have haj := hA.isHermitian.apply 1 0
  have hbj := hB.isHermitian.apply 0 1
  rw [← haj,← hbj] at hre
  simp [star_mul,Complex.add_re,Complex.mul_re] at hre ⊢
  linarith

noncomputable def blockBasis (m : ℕ) (k : Fin m) (a b : Fin 2) : BasisIndex (m*2) :=
  (regroupEquiv m (Fin 2)).symm (fun j=>if j=k then pairOf a b else pairOf 0 0)

lemma block_entry {m : ℕ} (R : Fin m→StateMatrix 2) (k : Fin m) (a b c d : Fin 2) :
    blockTensor R (blockBasis m k a b) (blockBasis m k c d) =
      R k (pairOf a b) (pairOf c d)*∏ j ∈ Finset.univ.erase k,R j (pairOf 0 0) (pairOf 0 0) := by
  classical
  change (∏ j, R j (regroupEquiv m (Fin 2) (blockBasis m k a b) j) (regroupEquiv m (Fin 2) (blockBasis m k c d) j))=_
  simp only [blockBasis,Equiv.apply_symm_apply]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  simp only [if_pos rfl]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  have hne := (Finset.mem_erase.mp hj).1
  simp [hne]

noncomputable def sepFunctional (m : ℕ) (k : Fin m) : StateMatrix (m*2) →ₗ[ℝ] ℝ where
  toFun R := (R (blockBasis m k 0 0) (blockBasis m k 0 0)).re +
    (R (blockBasis m k 1 1) (blockBasis m k 1 1)).re +
      2*(R (blockBasis m k 0 1) (blockBasis m k 1 0)).re
  map_add' A B := by simp [Matrix.add_apply,Complex.add_re]; ring
  map_smul' c A := by simp [Matrix.smul_apply,Complex.real_smul,Complex.mul_re]; ring

lemma product_sep_nonneg (m : ℕ) (k : Fin m) (F : Fin (m*2)→QubitMatrix)
    (hF : ∀ i,(F i).PosSemidef) : 0 ≤ sepFunctional m k (tensor F) := by
  classical
  rw [blockTensor_tensor]
  let R : Fin m→StateMatrix 2 := fun j=>tensor (fun l=>F (finProdFinEquiv (j,l)))
  let t := ∏ j ∈ Finset.univ.erase k,R j (pairOf 0 0) (pairOf 0 0)
  have ht : 0 ≤ t := by
    unfold t
    apply Finset.prod_nonneg
    intro j hj
    change 0 ≤ ∏ l : Fin 2,F (finProdFinEquiv (j,l)) (pairOf 0 0 l) (pairOf 0 0 l)
    exact Finset.prod_nonneg (fun l _=>(hF _).diag_nonneg)
  have him : t.im=0 := (Complex.nonneg_iff.mp ht).2.symm
  change 0 ≤ (blockTensor R (blockBasis m k 0 0) (blockBasis m k 0 0)).re+
    (blockTensor R (blockBasis m k 1 1) (blockBasis m k 1 1)).re+
    2*(blockTensor R (blockBasis m k 0 1) (blockBasis m k 1 0)).re
  simp only [block_entry]
  change 0 ≤ (R k (pairOf 0 0) (pairOf 0 0)*t).re+(R k (pairOf 1 1) (pairOf 1 1)*t).re+
    2*(R k (pairOf 0 1) (pairOf 1 0)*t).re
  simp only [Complex.mul_re,him,mul_zero,sub_zero]
  have h := two_factor_minor (F (finProdFinEquiv (k,0))) (F (finProdFinEquiv (k,1))) (hF _) (hF _)
  have hh : 0 ≤ (R k (pairOf 0 0) (pairOf 0 0)).re+(R k (pairOf 1 1) (pairOf 1 1)).re+2*(R k (pairOf 0 1) (pairOf 1 0)).re := by
    simpa [R,tensor,Fin.prod_univ_two,pairOf] using h
  nlinarith [mul_nonneg hh (Complex.nonneg_iff.mp ht).1]

lemma power_entangled (m : ℕ) (hm : 1 ≤ m) : powerR m ∉ FullySeparable (m*2) := by
  classical
  let k : Fin m := ⟨0,by omega⟩
  have hgen : {ρ : StateMatrix (m*2) | ∃ factors : Fin (m*2)→QubitMatrix,
    (∀ j, WignerMaximum.IsDensity (factors j)) ∧ ρ=tensor factors} ⊆ (sepFunctional m k) ⁻¹' Set.Ici 0 := by
    rintro ρ ⟨F,hF,rfl⟩
    exact product_sep_nonneg m k F (fun j=>(hF j).1)
  have hs : FullySeparable (m*2)⊆(sepFunctional m k) ⁻¹' Set.Ici 0 :=
    convexHull_min hgen ((convex_Ici _).linear_preimage _)
  intro h
  have hh : 0 ≤ sepFunctional m k (powerR m) := hs h
  let t := ∏ j ∈ (Finset.univ : Finset (Fin m)).erase k,blockR (pairOf 0 0) (pairOf 0 0)
  have ht : t = Complex.ofReal ((1/5001:ℝ)^((Finset.univ : Finset (Fin m)).erase k).card) := by
    simp only [t,blockR,Matrix.smul_apply,Matrix.vecMulVec_apply,Pi.star_apply,smul_eq_mul,blockV,pairOf]
    simp [Complex.ofReal_pow,Complex.ofReal_div]
  change 0 ≤ (powerR m (blockBasis m k 0 0) (blockBasis m k 0 0)).re +
    (powerR m (blockBasis m k 1 1) (blockBasis m k 1 1)).re +
    2*(powerR m (blockBasis m k 0 1) (blockBasis m k 1 0)).re at hh
  simp only [powerR,block_entry] at hh
  change 0 ≤ (blockR (pairOf 0 0) (pairOf 0 0)*t).re+(blockR (pairOf 1 1) (pairOf 1 1)*t).re+
    2*(blockR (pairOf 0 1) (pairOf 1 0)*t).re at hh
  rw [ht] at hh
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hh
  have hp : 0<(1/5001:ℝ)^((Finset.univ : Finset (Fin m)).erase k).card := pow_pos (by norm_num) _
  norm_num [blockR,Matrix.smul_apply,Matrix.vecMulVec_apply,Pi.star_apply,smul_eq_mul,blockV,pairOf,Complex.mul_re,Complex.div_re,Complex.normSq] at hh
  have hp' : 0 < (1/5001:ℝ)^(m-1) := pow_pos (by norm_num) _
  linarith [hp']
