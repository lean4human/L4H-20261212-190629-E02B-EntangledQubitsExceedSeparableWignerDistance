import Target

open scoped BigOperators ComplexOrder MatrixOrder
open WignerMaximum Matrix

def zSign (a : ZMod 2) : ℂ := if a=0 then 1 else -1
lemma zSign_zero : zSign 0=1 := rfl
lemma zSign_one : zSign 1=-1 := by norm_num [zSign]
lemma zMod_two_cases (a : ZMod 2) : a=0 ∨ a=1 := by
  fin_cases a
  · left; rfl
  · right; rfl
lemma zSign_add (a b : ZMod 2) : zSign (a+b)=zSign a*zSign b := by
  have hh : (1:ZMod 2)+1=0 := by decide
  rcases zMod_two_cases a with rfl|rfl <;> rcases zMod_two_cases b with rfl|rfl <;> simp [hh,zSign_zero,zSign_one]
lemma zSign_star (a : ZMod 2) : star (zSign a)=zSign a := by
  unfold zSign; split <;> simp
lemma zSign_sq (a : ZMod 2) : zSign a*zSign a=1 := by
  unfold zSign; split <;> norm_num
lemma zSign_injective : Function.Injective zSign := by
  intro a b h
  rcases zMod_two_cases a with rfl|rfl <;> rcases zMod_two_cases b with rfl|rfl <;> norm_num [zSign_zero,zSign_one] at *

noncomputable def zDiagonal {n : ℕ} (a : Fin n→ZMod 2) (x : BasisIndex n) : ℂ :=
  ∏ k, zSign (a k*(x k : ℕ))

lemma zDiagonal_star {n : ℕ} (a : Fin n→ZMod 2) (x : BasisIndex n) :
    star (zDiagonal a x)=zDiagonal a x := by simp [zDiagonal,star_prod,zSign_star]
lemma zDiagonal_sq {n : ℕ} (a : Fin n→ZMod 2) (x : BasisIndex n) :
    zDiagonal a x*zDiagonal a x=1 := by simp [zDiagonal,← Finset.prod_mul_distrib,zSign_sq]

noncomputable def zUnitary {n : ℕ} (a : Fin n→ZMod 2) : Matrix.unitaryGroup (BasisIndex n) ℂ :=
  ⟨diagonal (zDiagonal a),by
    classical
    rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
    have h : (fun i=>zDiagonal a i*star (zDiagonal a i))=fun _=>1 := by
      funext i; rw [zDiagonal_star,zDiagonal_sq]
    simp only [Pi.star_apply]
    rw [h,Matrix.diagonal_one]⟩

noncomputable def zHom (n : ℕ) : Multiplicative (Fin n→ZMod 2) →* Matrix.unitaryGroup (BasisIndex n) ℂ where
  toFun a := zUnitary (Multiplicative.toAdd a)
  map_one' := by
    apply Subtype.ext
    change diagonal (zDiagonal (fun _=>0))=1
    have h : zDiagonal (fun _ : Fin n=>0)=fun _=>1 := by funext x; simp [zDiagonal,zSign]
    change diagonal (zDiagonal (fun _ : Fin n=>0))=diagonal (fun _=>1)
    rw [h]
  map_mul' a b := by
    apply Subtype.ext
    change diagonal (zDiagonal (fun i=>Multiplicative.toAdd a i+Multiplicative.toAdd b i)) =
      diagonal (zDiagonal (Multiplicative.toAdd a))*diagonal (zDiagonal (Multiplicative.toAdd b))
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext x
    simp [zDiagonal,add_mul,zSign_add,Finset.prod_mul_distrib]

lemma zDiag_test {n : ℕ} (a : Fin n→ZMod 2) (k : Fin n) :
    zDiagonal a (fun i=>if i=k then 1 else 0)=zSign (a k) := by
  classical
  unfold zDiagonal
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  simp only [if_pos rfl,Fin.val_one, Nat.cast_one,mul_one]
  have htail : (∏ i ∈ Finset.univ.erase k,zSign (a i*((if i=k then 1 else 0 : Fin 2):ℕ)))=1 := by
    apply Finset.prod_eq_one
    intro i hi
    have hin : i≠k := (Finset.mem_erase.mp hi).1
    simp [hin,zSign]
  rw [htail,mul_one]
  simp

lemma zHom_inj (n : ℕ) : Function.Injective (zHom n) := by
  classical
  intro a b h
  change Multiplicative.toAdd a = Multiplicative.toAdd b
  funext k
  let x : BasisIndex n := fun i=>if i=k then 1 else 0
  have he := congrArg (fun g : Matrix.unitaryGroup (BasisIndex n) ℂ =>g.val x x) h
  change (diagonal (zDiagonal (Multiplicative.toAdd a))) x x=(diagonal (zDiagonal (Multiplicative.toAdd b))) x x at he
  simp only [Matrix.diagonal_apply_eq] at he
  apply zSign_injective
  simpa only [x,zDiag_test] using he

lemma zUnitary_pauli {n : ℕ} (a : Fin n→ZMod 2) : (zUnitary a).val ∈ pauliGroup n := by
  classical
  refine ⟨1,by simp,fun i=>if a i=0 then WignerMaximum.Pauli.I else .Z,?_⟩
  rw [one_smul]
  ext x y
  change (diagonal (zDiagonal a)) x y=∏ k,pauliMatrix (if a k=0 then WignerMaximum.Pauli.I else .Z) (x k) (y k)
  by_cases h : x=y
  · subst y; simp only [Matrix.diagonal_apply_eq,zDiagonal]
    apply Finset.prod_congr rfl
    intro k hk
    generalize a k = aa
    generalize x k = xx
    rcases zMod_two_cases aa with rfl|rfl <;> fin_cases xx <;> norm_num [zSign_zero,zSign_one,pauliMatrix,pauliZ,Matrix.one_apply]
  · rw [Matrix.diagonal_apply_ne _ h]
    symm
    obtain ⟨k,hk⟩ : ∃ k,x k≠y k := by
      by_contra hn;push_neg at hn;exact h (funext hn)
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    by_cases ha : a k=0
    · simp [ha,pauliMatrix,Matrix.one_apply,hk]
    · simp only [ha,if_false,pauliMatrix,pauliZ]
      generalize x k = xx at *
      generalize y k = yy at *
      fin_cases xx <;> fin_cases yy <;> simp_all

lemma zDiagonal_zero {n : ℕ} (a : Fin n→ZMod 2) : zDiagonal a 0=1 := by
  simp [zDiagonal,zSign]

lemma zDiagonal_single {n : ℕ} (k : Fin n) (x : BasisIndex n) :
    zDiagonal (Pi.single k 1) x = zSign (x k : ℕ) := by
  classical
  unfold zDiagonal
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  simp only [Pi.single_eq_same,one_mul]
  have htail : (∏ j ∈ Finset.univ.erase k,zSign ((Pi.single k 1 : Fin n→ZMod 2) j*(x j:ℕ)))=1 := by
    apply Finset.prod_eq_one
    intro j hj
    simp [(Finset.mem_erase.mp hj).1,zSign]
  rw [htail,mul_one]

lemma zSubgroup_nonempty (n : ℕ) : (Stab n).Nonempty := by
  classical
  let S := (zHom n).range
  let ψ : BasisIndex n→ℂ := Pi.single (0:BasisIndex n) 1
  refine ⟨Matrix.vecMulVec ψ (star ψ), S, ψ, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · intro g
    obtain ⟨a,ha⟩ := g.property
    have he : (g.val.val : StateMatrix n)=(zUnitary (Multiplicative.toAdd a)).val := congrArg Subtype.val ha.symm
    rw [he]; exact zUnitary_pauli _
  · have E := Equiv.ofInjective (zHom n) (zHom_inj n)
    change Nat.card ↥(Set.range (zHom n))=2^n
    rw [← Nat.card_congr E, Nat.card_eq_fintype_card]
    simp
  · intro g h
    obtain ⟨a,ha⟩ := g.property
    obtain ⟨b,hb⟩ := h.property
    apply Subtype.ext
    change g.val*h.val=h.val*g.val
    rw [← ha,← hb, ← map_mul, ← map_mul, mul_comm]
  · rw [Fintype.sum_eq_single (0:BasisIndex n)]
    · simp [ψ]
    · intro b hb
      simp [ψ,Pi.single_apply,hb]
  · intro v
    constructor
    · intro hv
      refine ⟨v 0,?_⟩
      funext x
      by_cases hx : x=0
      · subst x; simp [ψ]
      · obtain ⟨k,hk⟩ : ∃ k,x k≠0 := by
          by_contra hh; push_neg at hh; exact hx (funext hh)
        have hx1 : x k=1 := by omega
        let a : Multiplicative (Fin n→ZMod 2) := Multiplicative.ofAdd (Pi.single k 1)
        let g : S := ⟨zHom n a,⟨a,rfl⟩⟩
        have he := congrFun (hv g) x
        change (diagonal (zDiagonal (Pi.single k 1)) *ᵥ v) x=v x at he
        rw [Matrix.mulVec_diagonal, zDiagonal_single,hx1] at he
        have hvx : v x=0 := by
          simp [zSign_one] at he
          linear_combination -(1/2:ℂ)*he
        simp [ψ,Pi.single_apply,hx,hvx]
    · rintro ⟨c,rfl⟩ g
      obtain ⟨a,ha⟩ := g.property
      have he : (g.val.val : StateMatrix n)=(zUnitary (Multiplicative.toAdd a)).val := congrArg Subtype.val ha.symm
      rw [he]
      funext x
      change (diagonal (zDiagonal (Multiplicative.toAdd a))*ᵥ(c • ψ)) x=(c • ψ) x
      rw [Matrix.mulVec_diagonal]
      by_cases hx : x=0
      · subst x; simp [ψ,zDiagonal_zero]
      · simp [ψ,Pi.single_apply,hx]
