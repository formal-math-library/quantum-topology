import Canon.AlgebraicTopology.SingularHomology.ChainsOver.Sanity
import Canon.Lemmas.SingularCohomology.Simplex
import Canon.Published3.Topology.KuhnChain
import Mathlib.GroupTheory.Perm.Fin

/-!
# Tests for the chain of the cube

* The boundary of the chain of a map `F` of the cube is the alternating sum of the chains of its
  restrictions to the faces, `∑_k (-1)^k (F|_{x_k = 1} - F|_{x_k = 0})`.
* The chain of a path is the path, and a square is the difference of two triangles.
* A map of spaces carries the chain of `F` to the chain of its composite with `F`.
-/

namespace Published3.KuhnChain.Sanity

open CategoryTheory Simplicial Opposite SingularSimplex Published3
open TopCat.ChainsOverSanity (bd bd_single push push_single)

universe u v

variable (R : Type v) [CommRing R] {X : Type u} [TopologicalSpace X] {n : ℕ}

/-- The restriction of a map of the cube to the face `x_k = a`. -/
noncomputable def face (F : C(Fin (n + 1) → unitInterval, X)) (k : Fin (n + 1)) (a : unitInterval) :
    C(Fin n → unitInterval, X) :=
  F.comp ⟨fun x ↦ k.insertNth a x, by fun_prop⟩

/-- The permutation that starts with `k` and goes on with the other places in the order of `e`. -/
def startWith (k : Fin (n + 1)) (e : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  k.cycleRange.symm * Equiv.Perm.decomposeFin.symm (0, e)

theorem startWith_zero (k : Fin (n + 1)) (e : Equiv.Perm (Fin n)) : startWith k e 0 = k := by
  simp [startWith]

theorem startWith_succ (k : Fin (n + 1)) (e : Equiv.Perm (Fin n)) (j : Fin n) :
    startWith k e j.succ = k.succAbove (e j) := by
  simp [startWith]

theorem sign_startWith (k : Fin (n + 1)) (e : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign (startWith k e) = (-1) ^ (k : ℕ) * Equiv.Perm.sign e := by
  simp [startWith, Equiv.Perm.sign_mul, Fin.sign_cycleRange]

theorem startWith_bijective :
    Function.Bijective fun p : Fin (n + 1) × Equiv.Perm (Fin n) ↦ startWith p.1 p.2 := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp [Fintype.card_perm, Nat.factorial_succ]⟩
  rintro ⟨k, e⟩ ⟨l, f⟩ h
  have hk : k = l := by
    have := congrArg (fun π : Equiv.Perm (Fin (n + 1)) ↦ π 0) h
    simpa [startWith_zero] using this
  subst hk
  refine Prod.ext rfl (Equiv.ext fun j ↦ ?_)
  have := congrArg (fun π : Equiv.Perm (Fin (n + 1)) ↦ π j.succ) h
  simpa [startWith_succ] using this

theorem kuhnVertex_startWith_succ (k : Fin (n + 1)) (e : Equiv.Perm (Fin n)) (j : Fin (n + 1)) :
    kuhnVertex (startWith k e) j.succ = k.insertNth (α := fun _ ↦ ℤ) 1 (kuhnVertex e j) := by
  refine (Fin.insertNth_eq_iff.2 ⟨?_, ?_⟩).symm
  · have : (startWith k e).symm k = 0 := by rw [Equiv.symm_apply_eq, startWith_zero]
    simp [kuhnVertex, this]
  · funext c
    obtain ⟨m, rfl⟩ := e.surjective c
    have : (startWith k e).symm (k.succAbove (e m)) = m.succ := by
      rw [Equiv.symm_apply_eq, startWith_succ]
    simp [kuhnVertex, Fin.removeNth, this]

theorem kuhnVertex_startWith_castSucc (k : Fin (n + 1)) (e : Equiv.Perm (Fin n))
    (j : Fin (n + 1)) : kuhnVertex (startWith k e * finRotate (n + 1)) j.castSucc =
      k.insertNth (α := fun _ ↦ ℤ) 0 (kuhnVertex e j) := by
  refine (Fin.insertNth_eq_iff.2 ⟨?_, ?_⟩).symm
  · have : (startWith k e * finRotate (n + 1)).symm k = Fin.last n := by
      rw [Equiv.symm_apply_eq, Equiv.Perm.mul_apply, finRotate_last, startWith_zero]
    simp [kuhnVertex, this, Fin.le_last]
  · funext c
    obtain ⟨m, rfl⟩ := e.surjective c
    have : (startWith k e * finRotate (n + 1)).symm (k.succAbove (e m)) = m.castSucc := by
      rw [Equiv.symm_apply_eq, Equiv.Perm.mul_apply, finRotate_apply, Fin.coeSucc_eq_succ,
        startWith_succ]
    simp [kuhnVertex, Fin.removeNth, this]

/-- The inclusion of the `i`-th face of the standard simplex. -/
noncomputable def faceMap (i : Fin (n + 2)) :
    C(stdSimplex ℝ (Fin (n + 1)), stdSimplex ℝ (Fin (n + 2))) :=
  ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map _⟩

theorem kuhnMap_faceMap (π : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 2))
    (z : stdSimplex ℝ (Fin (n + 1))) (c : Fin (n + 1)) :
    (kuhnMap π (faceMap i z) c : ℝ) = ∑ j, z j * (kuhnVertex π (i.succAbove j) c : ℤ) :=
  affine_map (fun j ↦ ((kuhnVertex π j c : ℤ) : ℝ)) i.succAbove z

/-- The face of the simplex of a permutation that lies in a face of the cube. -/
theorem kuhnMap_comp_faceMap (π : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 2)) (k : Fin (n + 1))
    (e : Equiv.Perm (Fin n)) (a : ℤ) (b : unitInterval) (hab : (a : ℝ) = b)
    (h : ∀ j, kuhnVertex π (i.succAbove j) = k.insertNth (α := fun _ ↦ ℤ) a (kuhnVertex e j)) :
    (kuhnMap π).comp (faceMap i) = (⟨fun x ↦ k.insertNth b x, by fun_prop⟩ :
      C(Fin n → unitInterval, Fin (n + 1) → unitInterval)).comp (kuhnMap e) := by
  refine ContinuousMap.ext fun z ↦ (Fin.insertNth_eq_iff.2 ⟨?_, ?_⟩).symm
  · refine Subtype.ext ((kuhnMap_faceMap π i z k).trans ?_).symm
    simp only [h, Fin.insertNth_apply_same, ← Finset.sum_mul, hab]
    exact (congrArg (· * (b : ℝ)) z.2.2).trans (one_mul _)
  · refine funext fun c ↦ Subtype.ext ((kuhnMap_faceMap π i z (k.succAbove c)).trans ?_).symm
    simp only [h, Fin.insertNth_apply_succAbove]
    rfl

/-- The chain of a cube, as a finitely supported function on the singular simplices. -/
noncomputable def chain (F : C(Fin n → unitInterval, X)) :
    (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ →₀ R :=
  kuhnChain R F

theorem chain_eq (F : C(Fin n → unitInterval, X)) : chain R F = ∑ π : Equiv.Perm (Fin n),
    Finsupp.single (ofMap (F.comp (kuhnMap π))) ((Equiv.Perm.sign π : ℤ) : R) :=
  rfl

/-- The sum of the `i`-th faces of the simplices of a cube. -/
noncomputable def faceSum (F : C(Fin (n + 1) → unitInterval, X)) (i : Fin (n + 2)) :
    (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ →₀ R :=
  ∑ π : Equiv.Perm (Fin (n + 1)), Finsupp.single (ofMap (F.comp ((kuhnMap π).comp (faceMap i))))
    ((Equiv.Perm.sign π : ℤ) : R)

theorem faceSum_zero (F : C(Fin (n + 1) → unitInterval, X)) :
    faceSum R F 0 = ∑ k : Fin (n + 1), (-1 : R) ^ (k : ℕ) • chain R (face F k 1) := by
  rw [faceSum, ← startWith_bijective.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [chain_eq, Finset.smul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  dsimp only
  rw [sign_startWith, kuhnMap_comp_faceMap (startWith k e) 0 k e 1 1 (by simp)
    fun j ↦ by rw [Fin.zero_succAbove, kuhnVertex_startWith_succ]]
  rw [Finsupp.smul_single]
  exact congrArg (Finsupp.single _) (by simp)

theorem faceSum_last (F : C(Fin (n + 1) → unitInterval, X)) :
    faceSum R F (Fin.last (n + 1)) =
      (-1 : R) ^ n • ∑ k : Fin (n + 1), (-1 : R) ^ (k : ℕ) • chain R (face F k 0) := by
  rw [faceSum, ← Equiv.sum_comp (Equiv.mulRight (finRotate (n + 1))),
    ← startWith_bijective.sum_comp, Fintype.sum_prod_type, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [chain_eq, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  dsimp only [Equiv.coe_mulRight]
  rw [Equiv.Perm.sign_mul, sign_startWith, sign_finRotate,
    kuhnMap_comp_faceMap (startWith k e * finRotate (n + 1)) (Fin.last (n + 1)) k e 0 0 (by simp)
    fun j ↦ by rw [Fin.succAbove_last, kuhnVertex_startWith_castSucc]]
  rw [Finsupp.smul_single, Finsupp.smul_single]
  exact congrArg (Finsupp.single _) (by simp [mul_comm])

theorem faceSum_middle (F : C(Fin (n + 1) → unitInterval, X)) (m : Fin n) :
    faceSum R F m.succ.castSucc = 0 := by
  have hne : m.castSucc ≠ m.succ := (Fin.castSucc_lt_succ (i := m)).ne
  have hv : ∀ (π : Equiv.Perm (Fin (n + 1))) j,
      kuhnVertex (π * Equiv.swap m.castSucc m.succ) (m.succ.castSucc.succAbove j) =
        kuhnVertex π (m.succ.castSucc.succAbove j) := by
    intro π j
    have hJ := Fin.val_ne_iff.2 (Fin.succAbove_ne m.succ.castSucc j)
    funext c
    have hp : (π * Equiv.swap m.castSucc m.succ).symm c =
        Equiv.swap m.castSucc m.succ (π.symm c) := rfl
    unfold kuhnVertex
    refine if_congr ?_ rfl rfl
    rw [hp, Fin.lt_def, Fin.lt_def, Equiv.swap_apply_def]
    simp only [Fin.val_castSucc, Fin.val_succ] at hJ ⊢
    split_ifs with h₁ h₂
    · rw [h₁, Fin.val_succ, Fin.val_castSucc]; omega
    · rw [h₂, Fin.val_succ, Fin.val_castSucc]; omega
    · rfl
  have hmap : ∀ π : Equiv.Perm (Fin (n + 1)),
      (kuhnMap (π * Equiv.swap m.castSucc m.succ)).comp (faceMap m.succ.castSucc) =
        (kuhnMap π).comp (faceMap m.succ.castSucc) := fun π ↦ ContinuousMap.ext fun z ↦
    funext fun c ↦ Subtype.ext (by
      refine (kuhnMap_faceMap _ _ z c).trans (Eq.trans ?_ (kuhnMap_faceMap _ _ z c).symm)
      simp only [hv])
  refine Finset.sum_involution (fun π _ ↦ π * Equiv.swap m.castSucc m.succ) (fun π _ ↦ ?_)
    (fun π _ _ h ↦ ?_) (fun _ _ ↦ Finset.mem_univ _) fun π _ ↦ ?_
  · rw [hmap, ← Finsupp.single_add]
    simp [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hne]
  · exact hne (Equiv.swap_eq_one_iff.1 (mul_eq_left.1 h))
  · simp [mul_assoc]

theorem bd_chain (F : C(Fin (n + 1) → unitInterval, X)) :
    bd R (TopCat.of X) n (chain R F) = ∑ k : Fin (n + 1),
      (-1 : R) ^ (k : ℕ) • (chain R (face F k 1) - chain R (face F k 0)) := by
  have h : bd R (TopCat.of X) n (chain R F) =
      ∑ i : Fin (n + 2), (-1 : R) ^ (i : ℕ) • faceSum R F i := by
    rw [chain_eq, map_sum]
    simp only [bd_single, faceSum, Finset.smul_sum, Finsupp.smul_single, smul_eq_mul]
    exact Finset.sum_comm
  have hmid : ∑ m : Fin n, (-1 : R) ^ (m.castSucc.succ : ℕ) • faceSum R F m.castSucc.succ = 0 :=
    Finset.sum_eq_zero fun m _ ↦ by rw [Fin.succ_castSucc, faceSum_middle, smul_zero]
  rw [h, Fin.sum_univ_succ, Fin.sum_univ_castSucc, hmid, faceSum_zero, Fin.succ_last, faceSum_last]
  simp only [Fin.val_zero, pow_zero, one_smul, zero_add, smul_sub, Finset.sum_sub_distrib,
    Fin.val_last, smul_smul, ← pow_add]
  rw [sub_eq_add_neg, show n.succ + n = 2 * n + 1 by omega, pow_succ, pow_mul]
  simp

/-- The boundary of the chain of a cube is the alternating sum of the chains of its faces. -/
theorem d_kuhnChain (F : C(Fin (n + 1) → unitInterval, X)) :
    (((TopCat.singularChainComplexOver R).obj (TopCat.of X)).d (n + 1) n).hom (kuhnChain R F) =
      ∑ k : Fin (n + 1),
        (-1 : R) ^ (k : ℕ) • (kuhnChain R (face F k 1) - kuhnChain R (face F k 0)) :=
  bd_chain R F

/-- The chain of a path is the path, run from `0` to `1`. -/
theorem kuhnChain_path (F : C(Fin 1 → unitInterval, X)) :
    kuhnChain R F = (Finsupp.single (ofMap (F.comp (kuhnMap 1))) 1 :
      (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ →₀ R) := by
  change chain R F = _
  rw [chain_eq, Fintype.sum_unique, Subsingleton.elim (default : Equiv.Perm (Fin 1)) 1]
  simp

/-- The chain of a square is the triangle with the corners `(0, 0)`, `(1, 0)`, `(1, 1)` minus the
triangle with the corners `(0, 0)`, `(0, 1)`, `(1, 1)`. -/
theorem kuhnChain_square (F : C(Fin 2 → unitInterval, X)) :
    kuhnChain R F = (Finsupp.single (ofMap (F.comp (kuhnMap 1))) 1 -
      Finsupp.single (ofMap (F.comp (kuhnMap (Equiv.swap 0 1)))) 1 :
        (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌ →₀ R) := by
  have h : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  change chain R F = _
  rw [chain_eq, h, Finset.sum_pair (by decide)]
  simp [sub_eq_add_neg]

/-- A map of spaces carries the chain of `F` to the chain of its composite with `F`. -/
theorem map_kuhnChain {Y : Type u} [TopologicalSpace Y] (G : C(X, Y))
    (F : C(Fin n → unitInterval, X)) :
    (((TopCat.singularChainComplexOver R).map (TopCat.ofHom G)).f n).hom (kuhnChain R F) =
      kuhnChain R (G.comp F) := by
  change push R (TopCat.ofHom G) n (chain R F) = chain R (G.comp F)
  rw [chain_eq, map_sum]
  simp only [push_single]
  rfl

end Published3.KuhnChain.Sanity
