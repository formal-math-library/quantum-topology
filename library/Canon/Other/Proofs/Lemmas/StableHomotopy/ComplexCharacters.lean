import Canon.Other.Proofs.Lemmas.StableHomotopy.AndersonDetection
import Canon.Other.Proofs.Lemmas.StableHomotopy.CharacterDualExists
import Canon.Other.Proofs.Lemmas.StableHomotopy.ClassDifference
import Canon.Other.Proofs.Lemmas.StableHomotopy.TorsionDiscrete

/-!
# Theories that are zero on the top degree are torsion

When the positive stable stems are torsion, the Eilenberg–MacLane spectrum of `ℂ` represents the
complex characters of stable homotopy. So a class to `Σ^(n+1) IZ(1)` that is zero in degree
`n + 1` is the boundary of a character `χ` of degree `n`, and it is killed by `m` as soon as the
`m`th power of `χ` has a logarithm.

## Main results

* `Canon.StableHomotopy.IsAndersonDual.isTorsionClass_of_inducedMap_eq_zero`
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open scoped unitInterval
open CategoryTheory Spectrum

/-- Classes of maps to `L` are the homomorphisms of stable homotopy in degree `k`. -/
def RepresentsHoms (L : Spectrum) (k : ℤ) : Prop :=
  ∀ B : Spectrum, Function.Bijective fun u : HomotopyClasses B L => inducedHom u k

namespace RepresentsHoms

variable {L L' : Spectrum} {k : ℤ}

/-- Representing homomorphisms depends only on the stable homotopy type. -/
theorem of_iso (h : RepresentsHoms L k)
    (i : stableEquivalences.Q.obj L' ≅ stableEquivalences.Q.obj L) : RepresentsHoms L' k :=
  fun B => by
    have hi := inducedMap_injective_of_iso i k
    refine ⟨fun u v e => (cancel_mono i.hom).1 ((h B).1 (AddMonoidHom.ext fun c => ?_)),
      fun f => ?_⟩
    · show inducedMap (u ≫ i.hom) k c = inducedMap (v ≫ i.hom) k c
      rw [inducedMap_comp, inducedMap_comp]
      exact congrArg _ (DFunLike.congr_fun e c)
    · obtain ⟨w, hw⟩ := (h B).2 ((inducedHom i.hom k).comp f)
      refine ⟨w ≫ i.inv, AddMonoidHom.ext fun c => hi ?_⟩
      refine (inducedMap_comp _ i.hom k c).symm.trans ?_
      rw [Category.assoc, i.inv_hom_id, Category.comp_id]
      exact DFunLike.congr_fun hw c

/-- The suspension represents homomorphisms one degree up. -/
theorem shift_one (h : RepresentsHoms L (k - ((1 : ℕ) : ℤ))) : RepresentsHoms (L.shift 1) k := by
  obtain ⟨⟨u₀⟩, ⟨v⟩⟩ := nonempty_loopEquivalence
  let E : stableEquivalences.Localization ≌ stableEquivalences.Localization :=
    CategoryTheory.Equivalence.mk suspensionClasses loopClasses u₀.symm v
  intro B
  let s : HomotopyClasses B.loop L ≃ HomotopyClasses (B.loop.shift 1) (L.shift 1) :=
    E.fullyFaithfulFunctor.homEquiv (X := stableEquivalences.Q.obj B.loop)
      (Y := stableEquivalences.Q.obj L)
  let j : stableEquivalences.Q.obj (B.loop.shift 1) ≅ stableEquivalences.Q.obj B :=
    v.app (stableEquivalences.Q.obj B)
  let eL := AddEquiv.mk' (L.shiftHomotopyEquiv 1 k) ofShift_add
  let eB : B.StableHomotopyGroup k ≃+ B.loop.StableHomotopyGroup (k - ((1 : ℕ) : ℤ)) :=
    (AddEquiv.ofBijective (inducedHom (A := B) (B := B.loop.shift 1) j.inv k)
      (show Function.Bijective (inducedMap (E := B) (F := B.loop.shift 1) j.inv k) from
        ((stableHomotopyFunctor k).mapIso j.symm).toEquiv.bijective)).trans
      (AddEquiv.mk' (B.loop.shiftHomotopyEquiv 1 k) ofShift_add)
  have key : ∀ w c, eL (inducedMap (j.inv ≫ s w) k c) = inducedMap w _ (eB c) := fun w c =>
    (congrArg eL (inducedMap_comp j.inv (s w) k c)).trans
      (ofShift_inducedMap_suspensionClasses w k _)
  have hs : ∀ u : HomotopyClasses B (L.shift 1), j.inv ≫ s (s.symm (j.hom ≫ u)) = u := fun u =>
    (congrArg (j.inv ≫ ·) (s.apply_symm_apply _)).trans (j.inv_hom_id_assoc u)
  refine ⟨fun u u' e => ?_, fun f => ?_⟩
  · have : s.symm (j.hom ≫ u) = s.symm (j.hom ≫ u') := (h _).1 (AddMonoidHom.ext fun a => by
      obtain ⟨c, rfl⟩ := eB.surjective a
      refine (key _ c).symm.trans (Eq.trans ?_ (key _ c))
      rw [hs, hs]
      exact congrArg eL (DFunLike.congr_fun e c))
    exact (hs u).symm.trans ((congrArg (fun w => j.inv ≫ s w) this).trans (hs u'))
  · obtain ⟨w, hw⟩ := (h _).2 ((eL.toAddMonoidHom.comp f).comp eB.symm.toAddMonoidHom)
    exact ⟨j.inv ≫ s w, AddMonoidHom.ext fun c => eL.injective ((key w c).trans
      ((DFunLike.congr_fun hw (eB c)).trans (congrArg (eL ∘ f) (eB.symm_apply_apply c))))⟩

/-- The shift by `j` represents homomorphisms in degree `j`. -/
theorem shift (h : RepresentsHoms L 0) : ∀ j : ℕ, RepresentsHoms (L.shift j) j
  | 0 => h.of_iso (stableEquivalences.Q.mapIso (shiftZeroIso L))
  | j + 1 => by
    have hj : RepresentsHoms (L.shift j) (((j + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) := by
      rw [show ((j + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) = j by push_cast; ring]
      exact h.shift j
    exact hj.shift_one.of_iso (stableEquivalences.Q.mapIso (shiftShiftIso L j).symm)

/-- A class that is zero in that degree is trivial. -/
theorem eq_trivial (h : RepresentsHoms L k) {B : Spectrum} {u : HomotopyClasses B L}
    (hu : ∀ c, inducedMap u k c = 0) : u = stableEquivalences.Q.map (trivialMap B L) :=
  (h B).1 (AddMonoidHom.ext fun c => (hu c).trans (inducedMap_trivial k c).symm)

end RepresentsHoms

/-- A spectrum that represents the characters with values in `D` represents the homomorphisms of
zeroth stable homotopy. -/
theorem representsHoms_of_characters {D : Type} [AddCommGroup D] {K : Spectrum}
    {θ : K.StableHomotopyGroup 0 → D} (hθ : K.IsAdditive 0 θ)
    (h : ∀ B : Spectrum, Set.BijOn (fun u : HomotopyClasses B K => θ ∘ inducedMap u 0) Set.univ
      {χ | B.IsAdditive 0 χ}) : RepresentsHoms K 0 := fun B => by
  refine ⟨fun u v e => (h B).injOn (Set.mem_univ _) (Set.mem_univ _)
    (funext fun c => congrArg θ (DFunLike.congr_fun e c)), fun f => ?_⟩
  obtain ⟨u, -, hu⟩ := (h B).surjOn (show B.IsAdditive 0 (hθ.toAddMonoidHom.comp f) from
    fun n m hm a b => (congrArg _ (mk_add_mk hm a b).symm).trans
      ((hθ.toAddMonoidHom.comp f).map_add _ _))
  exact ⟨u, AddMonoidHom.ext fun c => (bijective_of_characters hθ h).1 (congrFun hu c)⟩

/-- With torsion positive stems an Eilenberg–MacLane spectrum of `ℂ` represents the homomorphisms
of zeroth stable homotopy. -/
theorem IsEilenbergMacLane.representsHoms
    (hstem : ∀ k : ℤ, 0 < k → ∀ c : sphereSpectrum.StableHomotopyGroup k,
      ∃ e : ℕ, 0 < e ∧ e • c = 0)
    {H : Spectrum} {ι : H.StableHomotopyGroup 0 → ℂ} (hH : IsEilenbergMacLane ℂ H ι) :
    RepresentsHoms H 0 := by
  let : DivisibleBy ℂ ℕ := AddGroup.divisibleByNatOfDivisibleByInt ℂ
  obtain ⟨C, θ, hθ, hC⟩ := exists_characterDual ℂ
  have hb := bijective_of_characters hθ hC
  have hrep := representsHoms_of_characters hθ hC
  have hneg : ∀ k : ℤ, k < 0 → Subsingleton (C.StableHomotopyGroup k) := fun k hk => by
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = -(j : ℤ) := ⟨k.natAbs, by omega⟩
    obtain ⟨R, hR⟩ := exists_shift_reading C j j 0 (by ring)
    obtain ⟨P, hP⟩ := exists_shift_reading C j 0 (-(j : ℤ)) (by ring)
    have : Subsingleton (HomotopyClasses sphereSpectrum (C.shift j)) := ⟨fun u v =>
      (hrep.shift j sphereSpectrum).1 (AddMonoidHom.ext fun c => by
        obtain ⟨e, he, hc⟩ := hstem j (by omega) c
        refine hR.1 (hb.1 ?_)
        have key : ∀ w : HomotopyClasses sphereSpectrum (C.shift j),
            θ (R (inducedMap w j c)) = 0 := fun w => by
          let g := (hθ.toAddMonoidHom.comp R).comp (inducedHom w j)
          have h : e • g c = 0 := by rw [← map_nsmul, hc, map_zero]
          exact (smul_eq_zero.1 h).resolve_left he.ne'
        exact (key u).trans (key v).symm)⟩
    have := (sphereClassesEquiv (C.shift j)).symm.subsingleton
    exact hP.2.subsingleton
  obtain ⟨u, -, hu⟩ := (hC H).surjOn hH.1
  obtain ⟨X, s, f, hs, hf⟩ := Spectrum.exists_roof u
  have hf' : stableEquivalences f := fun k => by
    have hX := fun h => @Equiv.subsingleton _ _ (Equiv.ofBijective _ (hs k)) (hH.2.2 k h)
    rcases lt_trichotomy k 0 with hk | rfl | hk
    · have := hX hk.ne
      exact ⟨Function.injective_of_subsingleton _, fun c => ⟨0, (hneg k hk).elim _ _⟩⟩
    · refine (Function.Bijective.of_comp_iff' hb _).1 ?_
      rw [show θ ∘ stableHomotopyMap f 0 = ι ∘ stableHomotopyMap s 0 from funext fun c => by
        rw [Function.comp_apply, ← inducedMap_Q f, ← hf, inducedMap_comp, inducedMap_Q]
        exact congrFun hu _]
      exact hH.2.1.comp (hs 0)
    · have := hX hk.ne'
      exact ⟨Function.injective_of_subsingleton _, fun c =>
        ⟨0, (subsingleton_of_characters (fun B => (hC B).injOn) hk).elim _ _⟩⟩
  exact hrep.of_iso ((Localization.Construction.wIso s hs).symm ≪≫
    Localization.Construction.wIso f hf')

/-- A class to the fibre whose projection is trivial comes from the loops of the target. -/
theorem exists_comp_fibreBoundary {B E F : Spectrum} (φ : E ⟶ F)
    (u : HomotopyClasses B (homotopyFibre φ))
    (h : u ≫ stableEquivalences.Q.map (fibreProjection φ) =
      stableEquivalences.Q.map (trivialMap B E)) :
    ∃ w : HomotopyClasses B F.loop, w ≫ stableEquivalences.Q.map (fibreBoundary φ) = u := by
  let p := fibreProjection φ
  let R : homotopyFibre p ⟶ F.loop := fibreToCofibreLoop p ≫ loopMap (cofibreFibreDesc φ)
  have hR : stableEquivalences R := MorphismProperty.comp_mem _ _ _ (fibreToCofibreLoop_mem p)
    (loopMap_mem (cofibreFibreDesc_mem φ))
  let ι₀ : F.loop ⟶ homotopyFibre p :=
    { app := fun k => ⟨fun q => (⟨((fibreBoundary φ).app k q, ContinuousMap.const I (E.base k)),
          rfl, rfl⟩ : FibreSpace p k),
        ((map_continuous _).prodMk continuous_const).subtype_mk _⟩
      map_base := fun k => Subtype.ext (Prod.ext ((fibreBoundary φ).map_base k) rfl)
      comm := fun k t q => Subtype.ext (Prod.ext ((fibreBoundary φ).comm k t q)
        (ContinuousMap.ext fun _ =>
          (E.structureMap_collapse k t _ (Or.inr (Or.inr rfl))).symm)) }
  have e : ι₀ ≫ R = loopConcat (trivialMap F.loop F.loop) F.reverse := by
    refine Spectrum.Hom.ext (funext fun k => ContinuousMap.ext fun q =>
      Path.ext (funext fun s => ?_))
    show (cofibreFibreDesc φ).app k (fibreCofibreLoop p _ s) =
      ((Path.refl (F.base k)).trans (asPath q).symm) s
    simp only [fibreCofibreLoop, Path.trans_apply]
    split_ifs
    · exact φ.map_base k
    · rfl
  have hι : stableEquivalences ι₀ := fun k => by
    refine (Function.Bijective.of_comp_iff' (hR k) _).1 ?_
    rw [← stableHomotopyMap_comp, e]
    convert (Equiv.neg (F.loop.StableHomotopyGroup k)).bijective using 1
    funext c
    rw [stableHomotopyMap_loopConcat, stableHomotopyMap_trivialMap, zero_add,
      stableHomotopyMap_reverse]
    rfl
  obtain ⟨X, s, f, hs, hf⟩ := Spectrum.exists_roof u
  have hn : stableEquivalences.Q.map (f ≫ p) = stableEquivalences.Q.map (trivialMap X E) := by
    rw [Functor.map_comp, ← hf, Category.assoc, h, Q_comp_trivialMap]
  obtain ⟨X', t, ht, G, h₀, h₁⟩ := Spectrum.exists_homotopic_of_Q_map_eq hn
  have e₀ := fun k x => DFunLike.congr_fun (congrFun (congrArg Spectrum.Hom.app h₀) k) x
  have e₁ := fun k x => DFunLike.congr_fun (congrFun (congrArg Spectrum.Hom.app h₁) k) x
  let v : X' ⟶ homotopyFibre p :=
    { app := fun k => ⟨fun x => (⟨((t ≫ f).app k x,
          (pathOf (G.app k x)).comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩),
          (congrArg (pathOf (G.app k x)) unitInterval.symm_zero).trans (e₁ k x),
          (congrArg (pathOf (G.app k x)) unitInterval.symm_one).trans (e₀ k x)⟩ :
          FibreSpace p k),
        ((map_continuous _).prodMk ((ContinuousMap.continuous_precomp _).comp
          (map_continuous _))).subtype_mk _⟩
      map_base := fun k => Subtype.ext (Prod.ext ((t ≫ f).map_base k)
        (ContinuousMap.ext fun a =>
          congrArg (fun q => pathOf q (unitInterval.symm a)) (G.map_base k)))
      comm := fun k a x => Subtype.ext (Prod.ext ((t ≫ f).comm k a x)
        (ContinuousMap.ext fun b =>
          congrArg (fun q => pathOf q (unitInterval.symm b)) (G.comm k a x))) }
  have := MorphismProperty.Q_inverts stableEquivalences _ hs
  have := MorphismProperty.Q_inverts stableEquivalences _ ht
  have := MorphismProperty.Q_inverts stableEquivalences _ hι
  refine ⟨inv (stableEquivalences.Q.map s) ≫ inv (stableEquivalences.Q.map t) ≫
    stableEquivalences.Q.map v ≫ inv (stableEquivalences.Q.map ι₀), ?_⟩
  have hb : inv (stableEquivalences.Q.map ι₀) ≫ stableEquivalences.Q.map (fibreBoundary φ) =
      stableEquivalences.Q.map (fibreProjection p) := by
    rw [IsIso.inv_comp_eq, ← Functor.map_comp]
    exact congrArg _ (Spectrum.Hom.ext rfl)
  simp only [Category.assoc, hb]
  rw [← Functor.map_comp, show v ≫ fibreProjection p = t ≫ f from Spectrum.Hom.ext rfl,
    Functor.map_comp, IsIso.inv_hom_id_assoc, ← hf, IsIso.inv_hom_id_assoc]

/-- The functor behind torsion classes: loops of the shift. -/
abbrev shiftLoopClasses : stableEquivalences.Localization ⥤ stableEquivalences.Localization :=
  Localization.Construction.lift
    (gammaTwistFunctor ⋙ Action.forget Spectrum TwoGroup ⋙ stableEquivalences.Q)
    fun _ _ _ h => MorphismProperty.Q_inverts _ _ (gammaTwistFunctor_map_mem h)

/-- On honest maps it gives the loops of the shifted map. -/
theorem shiftLoopClasses_map_Q {E F : Spectrum} (φ : E ⟶ F) :
    shiftLoopClasses.map (stableEquivalences.Q.map φ) =
      stableEquivalences.Q.map (loopMap (shiftMap φ 1)) :=
  Category.id_comp _

/-- Multiples commute with every class. -/
theorem loopMultiple_natural (m : ℕ) {E F : Spectrum} (u : HomotopyClasses E F) :
    shiftLoopClasses.map u ≫ stableEquivalences.Q.map ((F.shift 1).loopMultiple m) =
      stableEquivalences.Q.map ((E.shift 1).loopMultiple m) ≫ shiftLoopClasses.map u := by
  let τ : shiftLoopClasses ⟶ shiftLoopClasses := Localization.Construction.natTransExtension
    { app := fun E => stableEquivalences.Q.map ((E.shift 1).loopMultiple m)
      naturality := fun E F φ => by
        change shiftLoopClasses.map (stableEquivalences.Q.map φ) ≫ _ =
          _ ≫ shiftLoopClasses.map (stableEquivalences.Q.map φ)
        rw [shiftLoopClasses_map_Q]
        exact ((Functor.map_comp _ _ _).symm.trans (congrArg _
          (loopMap_comp_loopMultiple (shiftMap φ 1) m))).trans (Functor.map_comp _ _ _) }
  have e : ∀ E, τ.app (stableEquivalences.Q.obj E) =
      stableEquivalences.Q.map ((E.shift 1).loopMultiple m) := fun E =>
    congr_app (Localization.Construction.whiskerLeft_natTransExtension _) E
  have h := τ.naturality u
  erw [e, e] at h
  exact h

/-- The stable homotopy of the loops of a shift, with the degree moved, naturally in the
spectrum. -/
theorem exists_loopShift_reading (m : ℕ) (k j : ℤ) (hj : j = k + 1 - m) :
    ∃ P : ∀ E : Spectrum, (E.shift m).loop.StableHomotopyGroup k →+ E.StableHomotopyGroup j,
      (∀ E, Function.Bijective (P E)) ∧ ∀ {E F : Spectrum} (φ : E ⟶ F) c,
        P F (stableHomotopyMap (loopMap (shiftMap φ m)) k c) =
          stableHomotopyMap φ j (P E c) := by
  subst hj
  refine ⟨fun E => (AddMonoidHom.mk' (E.ofShift m _) ofShift_add).comp
      (AddMonoidHom.mk' ((E.shift m).loopHomotopyEquiv k) loopHomotopyEquiv_add),
    fun E => (E.shiftHomotopyEquiv m _).bijective.comp
      ((E.shift m).loopHomotopyEquiv k).bijective, fun φ c => ?_⟩
  obtain ⟨a⟩ := c
  rfl

namespace IsAndersonDual

/-- With torsion positive stems, a class to `Σ^(n+1) IZ(1)` that is zero in degree `n + 1` is
torsion when every character of degree `n` has a power with a logarithm. -/
theorem isTorsionClass_of_inducedMap_eq_zero {J : Spectrum} (hJ : IsAndersonDual J) {n : ℕ}
    (hstem : ∀ k : ℤ, 0 < k → ∀ c : sphereSpectrum.StableHomotopyGroup k,
      ∃ e : ℕ, 0 < e ∧ e • c = 0)
    {B : Spectrum}
    (hlift : ∀ χ : B.StableHomotopyGroup n →+ Additive ℂˣ, ∃ m : ℕ, 0 < m ∧
      ∃ ψ : B.StableHomotopyGroup n →+ ℂ, ∀ a,
        Complex.exp (ψ a) = ((χ a).toMul : ℂ) ^ m)
    (u : HomotopyClasses B (theoryTarget J n))
    (hu : ∀ c, inducedMap u ((n : ℤ) + 1) c = 0) : IsTorsionClass u := by
  obtain ⟨H, K, e, ι, θ, hH, hK, he, ⟨j⟩⟩ := hJ
  have hHr := hH.representsHoms hstem
  have hKr := representsHoms_of_characters hK.1 hK.2
  let e' := shiftMap e (n + 1)
  -- the target is the fibre of the shifted exponential
  obtain ⟨X, s, f, hs, hf⟩ := Spectrum.exists_roof j.hom
  have hf' : stableEquivalences f := fun k => by
    have h : stableHomotopyMap f k = inducedMap j.hom k ∘ stableHomotopyMap s k :=
      funext fun c => by
        rw [Function.comp_apply, ← inducedMap_Q f, ← hf, inducedMap_comp, inducedMap_Q]
    rw [h]
    exact ((stableHomotopyFunctor k).mapIso j).toEquiv.bijective.comp (hs k)
  let a : (homotopyFibre e).shift ((n + 1 : ℕ) : ℤ) ⟶ homotopyFibre e' :=
    { app := fun _ => ContinuousMap.id _, map_base := fun _ => rfl, comm := fun _ _ _ => rfl }
  let b : homotopyFibre e' ⟶ (homotopyFibre e).shift ((n + 1 : ℕ) : ℤ) :=
    { app := fun _ => ContinuousMap.id _, map_base := fun _ => rfl, comm := fun _ _ _ => rfl }
  have ha : IsIso a := ⟨b, rfl, rfl⟩
  let iT : stableEquivalences.Q.obj (theoryTarget J n) ≅
      stableEquivalences.Q.obj (homotopyFibre e') :=
    (Localization.Construction.wIso _ (shiftMap_mem hs (n + 1))).symm ≪≫
      Localization.Construction.wIso _ (shiftMap_mem hf' (n + 1)) ≪≫
        stableEquivalences.Q.mapIso (asIso a)
  -- the boundary of a character
  have hproj : (u ≫ iT.hom) ≫ stableEquivalences.Q.map (fibreProjection e') =
      stableEquivalences.Q.map (trivialMap _ _) :=
    (hHr.shift (n + 1)).eq_trivial fun c => by
      rw [inducedMap_comp, inducedMap_comp, show inducedMap u ((n + 1 : ℕ) : ℤ) c = 0 from
        hu c, ← inducedMap_comp]
      exact (inducedHom (A := theoryTarget J n) (B := H.shift ((n + 1 : ℕ) : ℤ))
        (iT.hom ≫ stableEquivalences.Q.map (fibreProjection e')) ((n + 1 : ℕ) : ℤ)).map_zero
  obtain ⟨w, hw⟩ := exists_comp_fibreBoundary e' (u ≫ iT.hom) hproj
  have hHl : RepresentsHoms (H.shift ((n + 1 : ℕ) : ℤ)).loop n := (hHr.shift n).of_iso
    (loopClasses.mapIso (stableEquivalences.Q.mapIso (shiftShiftIso H n).symm) ≪≫
      (loopShiftIso (H.shift n)).symm)
  have hKl : RepresentsHoms (K.shift ((n + 1 : ℕ) : ℤ)).loop n := (hKr.shift n).of_iso
    (loopClasses.mapIso (stableEquivalences.Q.mapIso (shiftShiftIso K n).symm) ≪≫
      (loopShiftIso (K.shift n)).symm)
  obtain ⟨P, hP, hPnat⟩ := exists_loopShift_reading (n + 1) (n : ℤ) 0 (by push_cast; ring)
  let eH := (AddEquiv.ofBijective (P H) (hP H)).trans
    (AddEquiv.ofBijective hH.1.toAddMonoidHom hH.2.1)
  let αK := hK.1.toAddMonoidHom.comp (P K)
  have hαK : Function.Injective αK := (bijective_of_characters hK.1 hK.2).1.comp (hP K).1
  obtain ⟨m, hm, ψ, hψ⟩ := hlift (αK.comp (inducedHom w n))
  obtain ⟨wH, hwH⟩ := (hHl B).2 (eH.symm.toAddMonoidHom.comp ψ)
  -- `m` times the class is the image of the logarithm, so its boundary is trivial
  obtain ⟨i⟩ := nonempty_underlyingTwist_iso
  let L := (K.shift ((n + 1 : ℕ) : ℤ)).loop
  let iB := i.app (stableEquivalences.Q.obj B)
  let iK := i.app (stableEquivalences.Q.obj L)
  let z : HomotopyClasses B L :=
    iB.inv ≫ shiftLoopClasses.map w ≫ stableEquivalences.Q.map ((L.shift 1).loopMultiple m) ≫ iK.hom
  have hwm : ∀ c, inducedMap z n c = m • inducedMap w n c := fun c => by
    let d := inducedMap iB.inv n c
    have hd : inducedMap iK.hom n (inducedMap (shiftLoopClasses.map w) n d) = inducedMap w n c := by
      refine (inducedMap_comp (shiftLoopClasses.map w) iK.hom n d).symm.trans
        ((inducedMap_comp iB.inv _ n c).symm.trans ?_)
      refine congrArg (fun y => inducedMap (E := B) (F := L) y n c) ?_
      exact (congrArg (iB.inv ≫ ·) (i.hom.naturality w)).trans (iB.inv_hom_id_assoc w)
    refine (inducedMap_comp iB.inv _ n c).trans ((inducedMap_comp _ _ n d).trans
      ((inducedMap_comp _ iK.hom n _).trans ?_))
    refine (congrArg (inducedMap (E := (L.shift 1).loop) (F := L) iK.hom n)
      ((inducedMap_Q _ n _).trans (stableHomotopyMap_loopMultiple m _))).trans ?_
    exact ((inducedHom (A := (L.shift 1).loop) (B := L) iK.hom n).map_nsmul m _).trans
      (congrArg (m • ·) hd)
  have hz : z = wH ≫ stableEquivalences.Q.map (loopMap e') :=
    (hKl B).1 (AddMonoidHom.ext fun c => hαK (by
      show αK (inducedMap z n c) = αK (inducedMap (wH ≫ stableEquivalences.Q.map (loopMap e')) n c)
      rw [hwm, map_nsmul, inducedMap_comp, inducedMap_Q,
        show inducedMap wH n c = eH.symm (ψ c) from DFunLike.congr_fun hwH c]
      show m • (αK.comp (inducedHom w n)) c = hK.1.toAddMonoidHom (P K _)
      rw [hPnat]
      refine Additive.toMul.injective (Units.ext ?_)
      refine (Eq.trans ?_ (hψ c).symm).trans ((congrArg Complex.exp ?_).trans (he _).symm)
      · simp [Units.val_pow_eq_pow_val]
      · exact (eH.apply_symm_apply (ψ c)).symm))
  refine ⟨m, hm, ?_⟩
  have hmove : shiftLoopClasses.map w ≫ stableEquivalences.Q.map ((L.shift 1).loopMultiple m) =
      iB.hom ≫ z ≫ iK.inv := by
    have key : ∀ {A A' C D E : stableEquivalences.Localization} (i : A ≅ A') (f : A ⟶ C)
        (g : C ⟶ D) (k : D ≅ E), f ≫ g = i.hom ≫ (i.inv ≫ f ≫ g ≫ k.hom) ≫ k.inv := by
      intro A A' C D E i f g k
      simp
    exact key iB _ _ iK
  have hnat : iK.inv ≫ shiftLoopClasses.map (stableEquivalences.Q.map (fibreBoundary e')) =
      stableEquivalences.Q.map (fibreBoundary e') ≫
        (i.app (stableEquivalences.Q.obj (homotopyFibre e'))).inv :=
    (i.inv.naturality (stableEquivalences.Q.map (fibreBoundary e'))).symm
  have htriv : z ≫ stableEquivalences.Q.map (fibreBoundary e') =
      stableEquivalences.Q.map (trivialMap B (homotopyFibre e')) := by
    rw [hz, Category.assoc, ← Functor.map_comp, Q_loopMap_fibreBoundary, Q_comp_trivialMap]
  let M := fun E : Spectrum => stableEquivalences.Q.map ((E.shift 1).loopMultiple m)
  refine (cancel_mono (shiftLoopClasses.map iT.hom)).1 ?_
  refine Eq.trans ?_ (Q_trivialMap_comp (shiftLoopClasses.map iT.hom)).symm
  refine ((Category.assoc _ _ _).trans
    (congrArg (shiftLoopClasses.map u ≫ ·) (loopMultiple_natural m iT.hom).symm)).trans ?_
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ M (homotopyFibre e'))
    ((shiftLoopClasses.map_comp u iT.hom).symm.trans (congrArg _ hw.symm)))).trans ?_
  refine ((congrArg (· ≫ M (homotopyFibre e')) (shiftLoopClasses.map_comp w _)).trans
    ((Category.assoc _ _ _).trans (congrArg (shiftLoopClasses.map w ≫ ·)
      (loopMultiple_natural m (stableEquivalences.Q.map (fibreBoundary e')))))).trans ?_
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hmove)).trans ?_
  refine ((Category.assoc _ _ _).trans (congrArg (iB.hom ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (z ≫ ·) hnat).trans (Category.assoc _ _ _).symm)))).trans ?_
  exact (congrArg (iB.hom ≫ ·) ((congrArg (· ≫ _) htriv).trans (Q_trivialMap_comp _))).trans
    (Q_comp_trivialMap (A := (B.shift 1).loop) iB.hom)

end IsAndersonDual

end StableHomotopy

end Canon

end
