import Canon.Published3.CharacterVariety.UniversalProperty
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.Data.Int.Order.Units
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for the universal property of the `SL₂` representation ring

The two directions of the bijection on the entries of the universal matrices, its naturality in
the algebra and in the group, the number of points of the ring of a group of order two over the
field with three elements, the maps given by a trivial homomorphism and by a composite, and the
automorphism of the ring of an infinite cyclic group that is given by the inversion of the group.
-/

namespace Published3.CharacterVariety.Sanity

open _root_.CharacterVariety Matrix

section UniversalProperty

variable {k : Type*} [CommRing k] {Γ : Type*} [Group Γ] {B : Type*} [CommRing B] [Algebra k B]

/-- The representation attached to an algebra map `f` has the matrix entries `f (X(γ) i j)`. -/
theorem representationEquiv_entry (f : RepRing k Γ →ₐ[k] B) (γ : Γ) (i j : Fin 2) :
    (representationEquiv k Γ B f γ).1 i j = f (RepRing.univMatrix k Γ γ i j) :=
  rfl

/-- The algebra map attached to a representation `ρ` sends the entry `X(γ) i j` of the universal
matrix to the entry `(ρ γ) i j`. -/
theorem representationEquiv_symm_entry (ρ : Γ →* SpecialLinearGroup (Fin 2) B) (γ : Γ)
    (i j : Fin 2) :
    (representationEquiv k Γ B).symm ρ (RepRing.univMatrix k Γ γ i j) = (ρ γ).1 i j :=
  congrFun (congrFun (RepRing.map_liftHom_univMatrix (k := k) ρ γ) i) j

/-- The identity of the ring corresponds to the universal representation. -/
theorem representationEquiv_id :
    representationEquiv k Γ (RepRing k Γ) (AlgHom.id k (RepRing k Γ)) = RepRing.univRep k Γ :=
  rfl

/-- The universal property as the sources state it: every representation `ρ` of `Γ` in `SL₂(B)`
is obtained from the universal representation by exactly one algebra map, which is the one that
corresponds to `ρ`. -/
theorem comp_univRep_eq_iff (ρ : Γ →* SpecialLinearGroup (Fin 2) B) (h : RepRing k Γ →ₐ[k] B) :
    (SpecialLinearGroup.map (h : RepRing k Γ →+* B)).comp (RepRing.univRep k Γ) = ρ ↔
      h = (representationEquiv k Γ B).symm ρ :=
  (representationEquiv k Γ B).eq_symm_apply.symm

/-- The bijection is natural in the algebra: a map `g : B → C` after `f` corresponds to the
representation of `f`, read in `SL₂(C)` by `g`. -/
theorem representationEquiv_comp {C : Type*} [CommRing C] [Algebra k C] (g : B →ₐ[k] C)
    (f : RepRing k Γ →ₐ[k] B) :
    representationEquiv k Γ C (g.comp f) =
      (SpecialLinearGroup.map (g : B →+* C)).comp (representationEquiv k Γ B f) :=
  rfl

end UniversalProperty

section Points

/-- The representation of the group `{1, -1}` by the scalar matrices `1` and `-1`. -/
def signRep : ℤˣ →* SpecialLinearGroup (Fin 2) (ZMod 3) where
  toFun u := if u = 1 then 1 else -1
  map_one' := if_pos rfl
  map_mul' := by decide

/-- A matrix of determinant one over the field with three elements whose square is the identity
is `1` or `-1`. -/
theorem eq_one_or_neg_one (A : SpecialLinearGroup (Fin 2) (ZMod 3)) (h : A * A = 1) :
    A = 1 ∨ A = -1 := by
  have key : ∀ a b c d : ZMod 3, a * d - b * c = 1 → a * a + b * c = 1 → a * b + b * d = 0 →
      c * a + d * c = 0 → c * b + d * d = 1 →
      (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1) ∨ (a = -1 ∧ b = 0 ∧ c = 0 ∧ d = -1) := by decide
  have e (i j : Fin 2) : (A.1 * A.1) i j = (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) i j :=
    congrArg (fun B : SpecialLinearGroup (Fin 2) (ZMod 3) => B.1 i j) h
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at e
  rcases key (A.1 0 0) (A.1 0 1) (A.1 1 0) (A.1 1 1) (by rw [← Matrix.det_fin_two]; exact A.2)
    (e 0 0) (e 0 1) (e 1 0) (e 1 1) with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · left
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h1, h2, h3, h4]
  · right
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h1, h2, h3, h4]

/-- Value: over the field with three elements, the representation ring of the group `{1, -1}` of
order two has exactly two points.  They are the representations by the matrices `1` and `-1`, the
only matrices of determinant one whose square is the identity. -/
theorem card_points_signs : Nat.card (RepRing (ZMod 3) ℤˣ →ₐ[ZMod 3] ZMod 3) = 2 := by
  rw [Nat.card_congr (representationEquiv (ZMod 3) ℤˣ (ZMod 3)), Nat.card_eq_two_iff]
  refine ⟨1, signRep, fun h => ?_, Set.eq_univ_of_forall fun ρ => ?_⟩
  · have h' := congrArg (fun r : ℤˣ →* SpecialLinearGroup (Fin 2) (ZMod 3) => (r (-1)).1 0 0) h
    revert h'
    decide
  · rcases eq_one_or_neg_one (ρ (-1)) (by rw [← map_mul, ← map_one ρ]; rfl) with h | h
    · left
      ext u : 1
      rcases Int.units_eq_one_or u with rfl | rfl
      · rw [map_one, map_one]
      · rw [h]; rfl
    · right
      rw [Set.mem_singleton_iff]
      ext u : 1
      rcases Int.units_eq_one_or u with rfl | rfl
      · rw [map_one, map_one]
      · rw [h]; rfl

end Points

section Map

variable (k : Type*) [CommRing k] {Γ Δ Θ : Type*} [Group Γ] [Group Δ] [Group Θ]

/-- The map sends the entries of the universal matrix of `γ` to those of the universal matrix of
`f γ`. -/
theorem representationRingMap_entry (f : Γ →* Δ) (γ : Γ) (i j : Fin 2) :
    representationRingMap k f (RepRing.univMatrix k Γ γ i j) = RepRing.univMatrix k Δ (f γ) i j :=
  congrFun (congrFun (RepRing.map_map_univMatrix k f γ) i) j

/-- On the representations the map is the composition with `f`. -/
theorem representationEquiv_map (f : Γ →* Δ) {B : Type*} [CommRing B] [Algebra k B]
    (g : RepRing k Δ →ₐ[k] B) :
    representationEquiv k Γ B (g.comp (representationRingMap k f)) =
      (representationEquiv k Δ B g).comp f := by
  ext γ i j
  exact congrArg g (representationRingMap_entry k f γ i j)

/-- The identity of a group gives the identity. -/
theorem representationRingMap_id :
    representationRingMap k (MonoidHom.id Γ) = AlgHom.id k (RepRing k Γ) :=
  RepRing.map_id k

/-- The map of a composite is the composite of the maps. -/
theorem representationRingMap_comp (g : Δ →* Θ) (f : Γ →* Δ) :
    representationRingMap k (g.comp f) =
      (representationRingMap k g).comp (representationRingMap k f) :=
  RepRing.map_comp k g f

/-- Value: the trivial homomorphism sends the entries of every universal matrix to those of the
identity matrix. -/
theorem representationRingMap_one (γ : Γ) (i j : Fin 2) :
    representationRingMap k (1 : Γ →* Δ) (RepRing.univMatrix k Γ γ i j) =
      (1 : Matrix (Fin 2) (Fin 2) (RepRing k Δ)) i j := by
  rw [representationRingMap_entry, MonoidHom.one_apply]
  exact congrArg (fun A : SpecialLinearGroup (Fin 2) (RepRing k Δ) => A.1 i j)
    (map_one (RepRing.univRep k Δ))

end Map

section Congr

variable (k : Type*) [CommRing k] {Γ Δ Θ : Type*} [Group Γ] [Group Δ] [Group Θ]

/-- The isomorphism is the map given by the isomorphism of groups as a homomorphism. -/
theorem coe_representationRingCongr (e : Γ ≃* Δ) :
    (representationRingCongr k e : RepRing k Γ →ₐ[k] RepRing k Δ) =
      representationRingMap k e.toMonoidHom :=
  rfl

/-- On the representations the isomorphism is the composition with `e`. -/
theorem representationEquiv_congr (e : Γ ≃* Δ) {B : Type*} [CommRing B] [Algebra k B]
    (f : RepRing k Δ →ₐ[k] B) :
    representationEquiv k Γ B (f.comp (representationRingCongr k e).toAlgHom) =
      (representationEquiv k Δ B f).comp e.toMonoidHom :=
  representationEquiv_map k e.toMonoidHom f

/-- Two isomorphisms of groups one after the other give the composite of the isomorphisms of
rings. -/
theorem representationRingCongr_trans (e : Γ ≃* Δ) (e' : Δ ≃* Θ) :
    representationRingCongr k (e.trans e') =
      (representationRingCongr k e).trans (representationRingCongr k e') :=
  AlgEquiv.ext fun x => DFunLike.congr_fun (RepRing.map_comp k e'.toMonoidHom e.toMonoidHom) x

/-- Value: the inversion of an infinite cyclic group exchanges the diagonal entries of the
universal matrix of a generator and changes the signs of the other two, as the inversion of a
matrix of determinant one does. -/
theorem representationRingCongr_inv (i j : Fin 2) :
    let X := RepRing.univMatrix k (Multiplicative ℤ) (Multiplicative.ofAdd 1)
    representationRingCongr k (MulEquiv.inv (Multiplicative ℤ)) (X i j) =
      !![X 1 1, -X 0 1; -X 1 0, X 0 0] i j := by
  intro X
  have h : RepRing.univMatrix k (Multiplicative ℤ) (Multiplicative.ofAdd 1)⁻¹ = X.adjugate :=
    congrArg Subtype.val (map_inv (RepRing.univRep k (Multiplicative ℤ)) (Multiplicative.ofAdd 1))
  refine (representationRingMap_entry k (MulEquiv.inv (Multiplicative ℤ)).toMonoidHom
    _ i j).trans ?_
  rw [← adjugate_fin_two, ← h]
  rfl

end Congr

end Published3.CharacterVariety.Sanity
