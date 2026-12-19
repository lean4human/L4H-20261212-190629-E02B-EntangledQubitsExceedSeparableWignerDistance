import Target

open scoped BigOperators ComplexOrder MatrixOrder
open WignerMaximum Matrix

abbrev TensorBitPair := Fin 2 → Fin 2

def regroupEquiv (m : ℕ) (A : Type*) : (Fin (m*2)→A) ≃ (Fin m→Fin 2→A) where
  toFun f := fun k j => f (finProdFinEquiv (k,j))
  invFun f := fun k => f (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  left_inv f := by
    funext k
    exact congrArg f (finProdFinEquiv.apply_symm_apply k)
  right_inv f := by
    funext k j
    have h := finProdFinEquiv.symm_apply_apply (k,j)
    change f (finProdFinEquiv.symm (finProdFinEquiv (k,j))).1 (finProdFinEquiv.symm (finProdFinEquiv (k,j))).2=f k j
    rw [h]

noncomputable def blockTensor {m : ℕ} (R : Fin m→StateMatrix 2) : StateMatrix (m*2) :=
  fun x y => ∏ k, R k (regroupEquiv m (Fin 2) x k) (regroupEquiv m (Fin 2) y k)

lemma blockTensor_mul {m : ℕ} (R S : Fin m→StateMatrix 2) :
    blockTensor R*blockTensor S=blockTensor (fun k=>R k*S k) := by
  classical
  ext x y
  change (∑ z, (∏ k,R k (regroupEquiv m (Fin 2) x k) (regroupEquiv m (Fin 2) z k))*
    (∏ k,S k (regroupEquiv m (Fin 2) z k) (regroupEquiv m (Fin 2) y k))) = _
  simp_rw [← Finset.prod_mul_distrib]
  let f : Fin m→TensorBitPair→ℂ := fun k z=>R k (regroupEquiv m (Fin 2) x k) z*S k z (regroupEquiv m (Fin 2) y k)
  change (∑ z,∏ k,f k (regroupEquiv m (Fin 2) z k))=∏ k,∑ z,f k z
  calc
    _ = ∑ z : Fin m→TensorBitPair,∏ k,f k (z k) := Fintype.sum_equiv (regroupEquiv m (Fin 2)) _ _ (fun _=>rfl)
    _ = _ := (Fintype.prod_sum f).symm

lemma blockTensor_trace {m : ℕ} (R : Fin m→StateMatrix 2) :
    (blockTensor R).trace=∏ k,(R k).trace := by
  classical
  change (∑ x,∏ k,R k (regroupEquiv m (Fin 2) x k) (regroupEquiv m (Fin 2) x k))=∏ k,∑ x,R k x x
  calc
    _ = ∑ x : Fin m→TensorBitPair,∏ k,R k (x k) (x k) := Fintype.sum_equiv (regroupEquiv m (Fin 2)) _ _ (fun _=>rfl)
    _ = _ := (Fintype.prod_sum (fun k x=>R k x x)).symm

lemma blockTensor_tensor {m : ℕ} (F : Fin (m*2)→QubitMatrix) :
    tensor F=blockTensor (fun k=>tensor (fun j=>F (finProdFinEquiv (k,j)))) := by
  classical
  ext x y
  change (∏ i,F i (x i) (y i))=∏ k,∏ j,F (finProdFinEquiv (k,j)) (x (finProdFinEquiv (k,j))) (y (finProdFinEquiv (k,j)))
  calc
    _ = ∏ ij : Fin m×Fin 2, F (finProdFinEquiv ij) (x (finProdFinEquiv ij)) (y (finProdFinEquiv ij)) :=
      (Fintype.prod_equiv finProdFinEquiv _ _ (fun _=>rfl)).symm
    _ = _ := Fintype.prod_prod_type _
