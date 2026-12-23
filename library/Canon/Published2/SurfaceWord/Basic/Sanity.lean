/-
Tests for automorphisms that fix the surface word.
-/
import Canon.HomologyCylinder.Surface
import Canon.Lemmas.Links2.SurfaceWord.BoundaryAut
import Canon.Published2.SurfaceWord.Basic
import Canon.Published2.SurfaceGroup.Homology
import Canon.Published3.Surface.LickorishTwists
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# Tests for automorphisms that fix the surface word

On the first homology of the closed surface the Dehn twist is a transvection and the exchange a
permutation of the basis.  The group is `Published3.BoundaryAut` with other names for the generators.
-/

namespace Published2.SurfaceWord.BasicSanity

open FreeGroup (of lift)
open commutatorElement

variable {g n : ℕ}

/-- The twist along `b i` multiplies `a i` by `b i`. -/
theorem twist_a (i k : Fin g) : (twist i).1 (a k) = if k = i then a k * b k else a k :=
  FreeGroup.lift_apply_of ..

/-- The twist along `b i` fixes the second generators. -/
theorem twist_b (i k : Fin g) : (twist i).1 (b k) = b k :=
  FreeGroup.lift_apply_of (f := Sum.elim (fun k => if k = i then a k * b k else a k) b)
    (x := .inr k)

/-- Exchanging the two generators of the torus turns the boundary around. -/
theorem swap_notMem_stabilizer :
    FreeGroup.freeGroupCongr (Equiv.sumComm (Fin 1) (Fin 1)) ∉ stabilizer 1 := by
  intro h
  have h1 : ⁅b (0 : Fin 1), a (0 : Fin 1)⁆ = ⁅a (0 : Fin 1), b (0 : Fin 1)⁆ := by
    have h : FreeGroup.freeGroupCongr (Equiv.sumComm (Fin 1) (Fin 1)) (SurfaceGroup.relator 1) =
      SurfaceGroup.relator 1 := h
    simpa [SurfaceGroup.relator, map_commutatorElement] using h
  exact absurd h1 (by decide)

/-- Conjugation by the surface word, the Dehn twist along the boundary, fixes the surface word. -/
theorem conj_mem_stabilizer (g : ℕ) : MulAut.conj (SurfaceGroup.relator g) ∈ stabilizer g := by
  show SurfaceGroup.relator g * SurfaceGroup.relator g * (SurfaceGroup.relator g)⁻¹ = _
  group

/-- On the closed surface the twist along the boundary is trivial. -/
theorem toClosed_conj (g : ℕ) : toClosed g ⟨_, conj_mem_stabilizer g⟩ = 1 := by
  refine MulEquiv.ext fun x => QuotientGroup.induction_on x fun w => ?_
  show QuotientGroup.mk (SurfaceGroup.relator g * w * (SurfaceGroup.relator g)⁻¹) = _
  have h : (QuotientGroup.mk (SurfaceGroup.relator g) : SurfaceGroup g) = 1 :=
    PresentedGroup.one_of_mem rfl
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, h, one_mul, inv_one,
    mul_one]
  rfl

/-- The homology class of a word. -/
theorem homologyClass_mk (w : FreeGroup (Fin g ⊕ Fin g)) :
    SurfaceGroup.homologyClass ℤ g (QuotientGroup.mk w) =
      lift (fun x => Multiplicative.ofAdd (Pi.single x (1 : ℤ))) w := rfl

/-- The columns of the homology matrix of an automorphism. -/
theorem homologyMatrix_apply (φ : stabilizer g) (x y : Fin g ⊕ Fin g) :
    SurfaceGroup.homologyMatrix ℤ (toClosed g φ).toMonoidHom x y =
      (lift (fun x => Multiplicative.ofAdd (Pi.single x (1 : ℤ))) (φ.1 (of y))).toAdd x := rfl

/-- A Dehn twist acts on homology by a transvection. -/
theorem homologyMatrix_twist (i : Fin g) :
    SurfaceGroup.homologyMatrix ℤ (toClosed g (twist i)).toMonoidHom =
      Matrix.transvection (.inr i) (.inl i) 1 := by
  ext x y
  rw [homologyMatrix_apply, Matrix.transvection, Matrix.add_apply]
  rcases y with k | k
  · rw [twist_a]
    by_cases h : k = i
    · simp [h, Matrix.one_apply, Matrix.single_apply, Pi.single_apply, eq_comm]
    · simp [h, Ne.symm h, Matrix.one_apply, Pi.single_apply]
  · rw [twist_b]
    simp [Matrix.one_apply, Pi.single_apply]

/-- The images of the generators under an exchange. -/
theorem exchange_apply (i : Fin n) (k : Fin (n + 1)) :
    (exchange i).1 (a k) = (if k = i.castSucc then rim k * a i.succ * (rim k)⁻¹ else
      if k = i.succ then a i.castSucc else a k) ∧
    (exchange i).1 (b k) = if k = i.castSucc then rim k * b i.succ * (rim k)⁻¹ else
      if k = i.succ then b i.castSucc else b k :=
  ⟨FreeGroup.lift_apply_of .., FreeGroup.lift_apply_of ..⟩

/-- Commutators are trivial in a commutative group. -/
theorem commutator_eq_one {G : Type*} [CommGroup G] (x y : G) : ⁅x, y⁆ = 1 :=
  commutatorElement_eq_one_iff_mul_comm.2 (mul_comm x y)

/-- The exchange of two handles acts on homology by a permutation of the basis. -/
theorem homologyMatrix_exchange (i : Fin n) (x y : Fin (n + 1) ⊕ Fin (n + 1)) :
    SurfaceGroup.homologyMatrix ℤ (toClosed (n + 1) (exchange i)).toMonoidHom x y =
      if x = y.map (Equiv.swap i.castSucc i.succ) (Equiv.swap i.castSucc i.succ)
      then 1 else 0 := by
  have hi := i.castSucc_lt_succ.ne'
  rw [homologyMatrix_apply]
  rcases y with k | k
  · rw [(exchange_apply i k).1]
    by_cases h : k = i.castSucc
    · simp [h, Pi.single_apply, map_commutatorElement, commutator_eq_one]
    · by_cases h' : k = i.succ
      · simp [h', hi, Pi.single_apply]
      · simp [h, h', Pi.single_apply, Equiv.swap_apply_of_ne_of_ne]
  · rw [(exchange_apply i k).2]
    by_cases h : k = i.castSucc
    · simp [h, Pi.single_apply, map_commutatorElement, commutator_eq_one]
    · by_cases h' : k = i.succ
      · simp [h', hi, Pi.single_apply]
      · simp [h, h', Pi.single_apply, Equiv.swap_apply_of_ne_of_ne]

/-- An exchange moves the second handle to the place of the first. -/
theorem exchange_rim (i : Fin n) : (exchange i).1 (rim i.succ) = rim i.castSucc := by
  rw [map_commutatorElement, (exchange_apply i _).1, (exchange_apply i _).2]
  simp [i.castSucc_lt_succ.ne']

/-- For a free basis of the fundamental group of a surface with one boundary circle in which the
boundary loop is the surface word, these are the automorphisms that fix the boundary. -/
theorem mem_boundaryStabilizer_iff (S : Surface.OneBoundary g)
    (e : FundamentalGroup S.carrier S.basepoint ≃* FreeGroup (Fin g ⊕ Fin g))
    (he : Set.range (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(S.boundary, S.carrier))
      ⟨S.basepoint, S.basepoint_mem⟩) = Subgroup.zpowers (e.symm (SurfaceGroup.relator g)))
    (φ : MulAut (FundamentalGroup S.carrier S.basepoint)) :
    φ ∈ S.boundaryStabilizer ↔ (e.symm.trans φ).trans e ∈ stabilizer g := by
  rw [Surface.OneBoundary.boundaryStabilizer, he, mem_fixingSubgroup_iff]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact (congrArg e (h _ (Subgroup.mem_zpowers _))).trans (e.apply_symm_apply _)
  · rintro _ ⟨n, rfl⟩
    have h1 : φ (e.symm (SurfaceGroup.relator g)) = e.symm (SurfaceGroup.relator g) :=
      e.eq_symm_apply.2 h
    exact (map_zpow φ _ n).trans (by rw [h1])

/-- Up to the names of the generators the group is `Published3.BoundaryAut`. -/
theorem exists_mulEquiv_boundaryAut (g : ℕ) : ∃ e : stabilizer g ≃* Published3.BoundaryAut g,
    ∀ φ w, (e φ).1 (FreeGroup.map Published3.BoundaryAut.letter w) =
      FreeGroup.map Published3.BoundaryAut.letter (φ.1 w) :=
  ⟨toBoundaryAut g, toBoundaryAut_map⟩

/-- In the other notation the twist along `b i` is `Published3.BoundaryAut.twistB i`. -/
theorem toBoundaryAut_twist (i : Fin g) :
    toBoundaryAut g (twist i) = Published3.BoundaryAut.twistB i := by
  refine toBoundaryAut_eq fun k => ⟨?_, ?_⟩
  · rw [Published3.BoundaryAut.twistB, Published3.BoundaryAut.ofImages_of, twist_a]
    by_cases h : k = i <;> simp [h, Published3.BoundaryAut.letter]
  · rw [Published3.BoundaryAut.twistB, Published3.BoundaryAut.ofImages_of, twist_b]
    simp [Published3.BoundaryAut.letter]

end Published2.SurfaceWord.BasicSanity
