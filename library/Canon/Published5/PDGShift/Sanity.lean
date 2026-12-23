/-
Tests for the grading shift of p-DG modules on the homotopy category and on the derived category.
-/
import Canon.Algebra.PDG.Suspension
import Canon.Lemmas.Checks.PDG.CompactFree
import Canon.Lemmas.PDG.Derived.SuspensionSquare
import Canon.Lemmas.PDG.Morita.GroundAlg
import Canon.Published5.PDGShift

/-!
# Tests for the grading shift of p-DG modules

In the homotopy category and in the derived category the morphisms `A{t} ⟶ M` are the cycles of `M`
of degree `t` modulo the values of `∂^(p-1)`, and twice the suspension is the shift by `-pδ`.  The
shifts compose to shifts, so they are equivalences; over a field no two shifts of the point are
isomorphic.
-/

noncomputable section

open CategoryTheory

namespace Published5.PDG

open _root_.PDG

universe u

namespace ShiftSanity

section Ring

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ} {A : Alg k p δ}

/-- Value. The isomorphism of `M{0}` with `M` and its inverse are the identity on elements. -/
theorem shiftFunctorZeroIso_apply (M : Mod A) (m : M.carrier) :
    ((shiftFunctorZeroIso A).hom.app M).toLinearMap m = m ∧
      ((shiftFunctorZeroIso A).inv.app M).toLinearMap m = m :=
  ⟨rfl, rfl⟩

/-- Property. On a shifted module the isomorphism is the one that composes two shifts. -/
theorem shiftFunctorZeroIso_shift (M : Mod A) (s : ℤ) :
    (shiftFunctorZeroIso A).app (M.shift s) = Mod.shiftShiftIso M s 0 s (zero_add s) :=
  Iso.ext (Mod.hom_ext fun _ => rfl)

/-- Property. The shift of the homotopy category is the only functor that extends the shift of
modules. -/
theorem homotopyShift_unique (t : ℤ) (F : HomotopyCategory A ⥤ HomotopyCategory A) :
    toHomotopy A ⋙ F = Mod.shiftFunctor A t ⋙ toHomotopy A ↔ F = homotopyShift A t := by
  refine ⟨fun h => ?_, fun h => h ▸ CategoryTheory.Quotient.lift_spec _ _ _⟩
  exact CategoryTheory.Quotient.lift_unique _ _ _ _ h

/-- Property. The shift of the derived category is the only functor that extends the shift of the
homotopy category. -/
theorem derivedShift_unique (t : ℤ) (F : DerivedCategory A ⥤ DerivedCategory A) :
    derivedQ A ⋙ F = homotopyShift A t ⋙ derivedQ A ↔ F = derivedShift A t := by
  refine ⟨fun h => ?_, fun h => h ▸ Localization.Construction.fac _ _⟩
  exact Localization.Construction.uniq _ _ (h.trans (Localization.Construction.fac _ _).symm)

/-- An isomorphism of functors on the homotopy category that preserve quasi-isomorphisms gives one
of the functors that they induce on the derived category. -/
theorem nonempty_derived_iso {F G : HomotopyCategory A ⥤ HomotopyCategory A}
    {F' G' : DerivedCategory A ⥤ DerivedCategory A} (hF : derivedQ A ⋙ F' = F ⋙ derivedQ A)
    (hG : derivedQ A ⋙ G' = G ⋙ derivedQ A) (e : F ≅ G) : Nonempty (F' ≅ G') := by
  let l₁ : Localization.Lifting (derivedQ A) (quasiIso A) (F ⋙ derivedQ A) F' := ⟨eqToIso hF⟩
  let l₂ : Localization.Lifting (derivedQ A) (quasiIso A) (G ⋙ derivedQ A) G' := ⟨eqToIso hG⟩
  exact ⟨Localization.liftNatIso (derivedQ A) (quasiIso A) _ _ _ _
    (Functor.isoWhiskerRight e (derivedQ A))⟩

/-- Property. The shifts by zero are isomorphic to the identity functors. -/
theorem shift_zero : Nonempty (homotopyShift A 0 ≅ 𝟭 _) ∧ Nonempty (derivedShift A 0 ≅ 𝟭 _) := by
  let e : homotopyShift A 0 ≅ 𝟭 (HomotopyCategory A) := CategoryTheory.Quotient.natIsoLift _
    (Functor.isoWhiskerRight (shiftFunctorZeroIso A) (toHomotopy A))
  exact ⟨⟨e⟩, nonempty_derived_iso rfl rfl e⟩

/-- Property. The shift by `s` followed by the shift by `t` is the shift by `s + t`. -/
theorem shift_comp (s t : ℤ) :
    Nonempty (homotopyShift A s ⋙ homotopyShift A t ≅ homotopyShift A (s + t)) ∧
      Nonempty (derivedShift A s ⋙ derivedShift A t ≅ derivedShift A (s + t)) := by
  let e : homotopyShift A s ⋙ homotopyShift A t ≅ homotopyShift A (s + t) :=
    CategoryTheory.Quotient.natIsoLift _ (NatIso.ofComponents (fun M =>
      (toHomotopy A).mapIso (Mod.shiftShiftIso M s t (s + t) (add_comm t s))) fun f =>
        ((toHomotopy A).map_comp _ _).symm.trans ((congrArg (toHomotopy A).map
          (Mod.hom_ext fun x => rfl)).trans ((toHomotopy A).map_comp _ _)))
  exact ⟨⟨e⟩, nonempty_derived_iso rfl rfl e⟩

/-- Property. The shifts are equivalences, with the opposite shifts as inverses. -/
theorem isEquivalence_shift (t : ℤ) :
    (homotopyShift A t).IsEquivalence ∧ (derivedShift A t).IsEquivalence := by
  obtain ⟨⟨a⟩, ⟨a'⟩⟩ := shift_zero (A := A)
  have h : ∀ s r : ℤ, s + r = 0 → Nonempty (homotopyShift A s ⋙ homotopyShift A r ≅ 𝟭 _) ∧
      Nonempty (derivedShift A s ⋙ derivedShift A r ≅ 𝟭 _) := fun s r hsr => by
    obtain ⟨⟨b⟩, ⟨b'⟩⟩ := shift_comp (A := A) s r
    rw [hsr] at b b'
    exact ⟨⟨b ≪≫ a⟩, ⟨b' ≪≫ a'⟩⟩
  obtain ⟨⟨b⟩, ⟨b'⟩⟩ := h t (-t) (add_neg_cancel t)
  obtain ⟨⟨c⟩, ⟨c'⟩⟩ := h (-t) t (neg_add_cancel t)
  exact ⟨(CategoryTheory.Equivalence.mk _ _ b.symm c).isEquivalence_functor,
    (CategoryTheory.Equivalence.mk _ _ b'.symm c').isEquivalence_functor⟩

/-- Property. The shift of the derived category restricts to that of modules, and the isomorphism is
the one that this equality of functors gives. -/
theorem derivedShiftIso_eq (t : ℤ) :
    ∃ h : (toHomotopy A ⋙ derivedQ A) ⋙ derivedShift A t =
        Mod.shiftFunctor A t ⋙ toHomotopy A ⋙ derivedQ A,
      derivedShiftIso A t = eqToIso h :=
  ⟨rfl, rfl⟩

/-- Value. Twice the suspension is the shift by `-pδ`. -/
theorem suspension_square [Fact p.Prime] [CharP k p] :
    Nonempty (HomotopyCategory.suspension A ⋙ HomotopyCategory.suspension A ≅
        homotopyShift A (-((p : ℤ) * δ))) ∧
      Nonempty (DerivedCategory.suspension A ⋙ DerivedCategory.suspension A ≅
        derivedShift A (-((p : ℤ) * δ))) := by
  let e₁ : Mod.coneEmbFunctor A ⋙ toHomotopy A ≅
      (Mod.suspensionFunctor A ⋙ Mod.suspensionFunctor A) ⋙ toHomotopy A :=
    NatIso.ofComponents (fun M => @asIso _ _ _ _ _ (Mod.isIso_coneProj_emb M)) fun f =>
      ((toHomotopy A).map_comp _ _).symm.trans ((congrArg (toHomotopy A).map
        (Mod.hom_ext fun x => rfl)).trans ((toHomotopy A).map_comp _ _))
  let e₂ : Mod.coneEmbFunctor A ⋙ toHomotopy A ≅
      Mod.shiftFunctor A (-((p : ℤ) * δ)) ⋙ toHomotopy A :=
    NatIso.ofComponents (fun M => @asIso _ _ _ _ _ (Mod.isIso_coneEmbProj M)) fun f =>
      ((toHomotopy A).map_comp _ _).symm.trans ((congrArg (toHomotopy A).map
        (Mod.hom_ext fun x => rfl)).trans ((toHomotopy A).map_comp _ _))
  let e : HomotopyCategory.suspension A ⋙ HomotopyCategory.suspension A ≅
      homotopyShift A (-((p : ℤ) * δ)) :=
    CategoryTheory.Quotient.natIsoLift (homotopic A) (e₁.symm ≪≫ e₂)
  exact ⟨⟨e⟩, nonempty_derived_iso rfl rfl e⟩

end Ring

section Field

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A : Alg k p δ}

open Checks.CompactFree

/-- Two cycles of degree `t` give the same morphism out of `A{t}`, in the homotopy category or in
the derived category, exactly when they differ by a value of `∂^(p-1)`. -/
theorem map_ofCycle_eq_iff {M : Mod A} {t : ℤ} {y z : M.carrier} (hy : y ∈ M.grading t)
    (hyd : M.d y = 0) (hz : z ∈ M.grading t) (hzd : M.d z = 0) :
    ((toHomotopy A).map (ofCycle y hy hyd) = (toHomotopy A).map (ofCycle z hz hzd) ↔
        y - z ∈ LinearMap.range (M.d ^ (p - 1))) ∧
      ((derivedQ A).map ((toHomotopy A).map (ofCycle y hy hyd)) =
          (derivedQ A).map ((toHomotopy A).map (ofCycle z hz hzd)) ↔
        y - z ∈ LinearMap.range (M.d ^ (p - 1))) := by
  have h₁ : y - z ∈ LinearMap.range (M.d ^ (p - 1)) →
      (toHomotopy A).map (ofCycle y hy hyd) = (toHomotopy A).map (ofCycle z hz hzd) := by
    rintro ⟨w, hw⟩
    let dM := M.isInternal.chooseDecomposition
    have hp : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by
      have := (Fact.out : p.Prime).pos
      omega
    refine map_ofCycle_eq hz hzd hy hyd
      (w := DirectSum.decompose M.grading w (t - ((p : ℤ) - 1) * δ)) (Submodule.coe_mem _) ?_
    rw [← PComplex.decompose_map M.grading (f := M.d ^ (p - 1)) (c := ((p - 1 : ℕ) : ℤ) * δ)
      (fun n m hm => PComplex.pow_mem M.map_mem (p - 1) hm), hw, hp, sub_add_cancel,
      DirectSum.decompose_of_mem_same M.grading (sub_mem hy hz)]
  have h₂ : (derivedQ A).map ((toHomotopy A).map (ofCycle y hy hyd)) =
      (derivedQ A).map ((toHomotopy A).map (ofCycle z hz hzd)) →
        y - z ∈ LinearMap.range (M.d ^ (p - 1)) := fun h => by
    have hd : M.d (y - z) = 0 := by rw [map_sub, hyd, hzd, sub_zero]
    refine mem_range_of_map_eq_zero (sub_mem hy hz) hd ?_
    have : ofCycle (y - z) (sub_mem hy hz) hd = ofCycle y hy hyd - ofCycle z hz hzd :=
      Mod.hom_ext fun a => smul_sub (show A.carrier from a) y z
    rw [this, Functor.map_sub, Functor.map_sub, h, sub_self]
  exact ⟨⟨fun h => h₂ (congrArg _ h), h₁⟩, h₂, fun h => congrArg _ (h₁ h)⟩

/-- Value. The morphisms `A{t} ⟶ M` of the homotopy category are the cycles of `M` of degree `t`
modulo the values of `∂^(p-1)`. -/
theorem homotopyShift_hom (M : Mod A) (t : ℤ) :
    ∃ φ : {y : M.carrier // y ∈ M.grading t ∧ M.d y = 0} →
        ((homotopyShift A t).obj ((toHomotopy A).obj (Mod.regular A)) ⟶ (toHomotopy A).obj M),
      Function.Surjective φ ∧
        ∀ y z, φ y = φ z ↔ (y : M.carrier) - z ∈ LinearMap.range (M.d ^ (p - 1)) := by
  refine ⟨fun y => (toHomotopy A).map (ofCycle y.1 y.2.1 y.2.2), fun f => ?_,
    fun y z => (map_ofCycle_eq_iff y.2.1 y.2.2 z.2.1 z.2.2).1⟩
  obtain ⟨g, rfl⟩ := (toHomotopy A).map_surjective (X := (Mod.regular A).shift t) f
  obtain ⟨y, hy, hd, rfl⟩ := exists_ofCycle_eq g
  exact ⟨⟨y, hy, hd⟩, rfl⟩

/-- Value. The morphisms `A{t} ⟶ M` of the derived category are the cycles of `M` of degree `t`
modulo the values of `∂^(p-1)`. -/
theorem derivedShift_hom (M : Mod A) (t : ℤ) :
    ∃ φ : {y : M.carrier // y ∈ M.grading t ∧ M.d y = 0} →
        ((derivedShift A t).obj (toDerived (Mod.regular A)) ⟶ toDerived M),
      Function.Surjective φ ∧
        ∀ y z, φ y = φ z ↔ (y : M.carrier) - z ∈ LinearMap.range (M.d ^ (p - 1)) := by
  refine ⟨fun y => (derivedQ A).map ((toHomotopy A).map (ofCycle y.1 y.2.1 y.2.2)), fun f => ?_,
    fun y z => (map_ofCycle_eq_iff y.2.1 y.2.2 z.2.1 z.2.2).2⟩
  obtain ⟨g, rfl⟩ := exists_map_eq (r := t) f
  obtain ⟨y, hy, hd, rfl⟩ := exists_ofCycle_eq g
  exact ⟨⟨y, hy, hd⟩, rfl⟩

/-- Non-example. Different shifts of the field are not isomorphic in its derived category. -/
theorem eq_of_shift_iso {s t : ℤ}
    (e : (derivedShift (Ground.alg k p δ) s).obj (toDerived (Mod.regular (Ground.alg k p δ))) ≅
      (derivedShift (Ground.alg k p δ) t).obj (toDerived (Mod.regular (Ground.alg k p δ)))) :
    s = t := by
  let P : Mod (Ground.alg k p δ) := Mod.regular _
  by_contra hst
  obtain ⟨φ, hφ, -⟩ := derivedShift_hom (P.shift t) s
  obtain ⟨ψ, -, hψ⟩ := derivedShift_hom (P.shift s) s
  have h0 : ∀ y : k, y ∈ (P.shift t).grading s → y = 0 := fun y hy => by
    change y ∈ (if s - t = 0 then (⊤ : Submodule k k) else ⊥) at hy
    rwa [if_neg (sub_ne_zero.2 hst), Submodule.mem_bot] at hy
  have h1 : ∀ f g : (derivedShift (Ground.alg k p δ) s).obj (toDerived P) ⟶
      toDerived (P.shift t), f = g := fun f g => by
    obtain ⟨⟨y, hy⟩, rfl⟩ := hφ f
    obtain ⟨⟨z, hz⟩, rfl⟩ := hφ g
    exact congrArg φ (Subtype.ext ((h0 y hy.1).trans (h0 z hz.1).symm))
  have h2 : ∀ f g : (derivedShift (Ground.alg k p δ) s).obj (toDerived P) ⟶
      toDerived (P.shift s), f = g := fun f g =>
    (cancel_mono e.hom).1 (h1 _ _)
  have h3 : ∀ y : k, y ∈ (P.shift s).grading s := fun y => by
    change y ∈ (if s - s = 0 then (⊤ : Submodule k k) else ⊥)
    rw [if_pos (sub_self s)]
    trivial
  obtain ⟨w, hw⟩ := (hψ ⟨(1 : k), h3 1, rfl⟩ ⟨(0 : k), h3 0, rfl⟩).1 (h2 _ _)
  have hd : (P.shift s).d ^ (p - 1) = 0 := zero_pow (M₀ := Module.End k k) (by
    have := (Fact.out : p.Prime).two_le
    omega)
  rw [hd] at hw
  exact one_ne_zero (α := k) ((sub_zero (1 : k)).symm.trans hw.symm)

end Field

end ShiftSanity

end Published5.PDG

end
