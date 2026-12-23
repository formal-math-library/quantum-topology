import Canon.Other.Proofs.Lemmas.StableHomotopy.AndersonDualGroups
import Canon.Other.Proofs.Lemmas.StableHomotopy.BorelCone
import Canon.Other.Proofs.Lemmas.StableHomotopy.BorelFibreMaps
import Canon.Other.Proofs.Lemmas.StableHomotopy.CofibreExact
import Canon.Other.Proofs.Lemmas.StableHomotopy.FibreCofibre

/-!
# Fibre and cone of the twist of a map

The twist commutes with homotopy fibres: a path of loops is a loop of paths. So the fibre of the
twist of a map is trivial where that of the map is, and the reflection negates its stable
homotopy. The cone, whose loops are the fibre up to stable equivalence, inherits both properties
one degree up.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory
open scoped unitInterval

namespace Spectrum

variable {E F : Spectrum} (i : E ⟶ F)

/-- The homotopy fibre is trivial in a degree in which the map is one to one and, one degree up,
onto. -/
theorem subsingleton_homotopyFibre {k : ℤ}
    (hs : Function.Surjective (stableHomotopyMap i (k + 1)))
    (hi : Function.Injective (stableHomotopyMap i k)) :
    Subsingleton ((homotopyFibre i).StableHomotopyGroup k) := by
  refine subsingleton_of_forall_eq 0 fun c => ?_
  have hc : stableHomotopyMap (fibreProjection i) k c = 0 := by
    refine hi (Eq.trans ?_ (stableHomotopyMap_zero i k).symm)
    exact stableHomotopyMap_fibreProjection i k c
  obtain ⟨β, rfl⟩ := exists_boundaryHom_eq i c hc
  obtain ⟨x, rfl⟩ := hs β
  exact boundaryHom_map i k x

/-- A point of the fibre of the map of loops read as a loop in the fibre. -/
def loopOfFibrePoint {n : ℕ} (p : FibreSpace (loopMap (shiftMap i 1)) n) :
    Path ((homotopyFibre (shiftMap i 1)).base n) ((homotopyFibre (shiftMap i 1)).base n) where
  toFun t := (⟨(asPath p.1.1 t,
    ⟨fun s => asPath (pathOf (T := (F.shift 1).loop) p.1.2 s) t,
      Continuous.eval (F := Path ((F.shift 1).base n) ((F.shift 1).base n))
        (map_continuous p.1.2) continuous_const⟩),
    congrArg (fun q => asPath q t) p.2.1, congrArg (fun q => asPath q t) p.2.2⟩ :
      FibreSpace (shiftMap i 1) n)
  continuous_toFun := by
    refine ((asPath p.1.1).continuous.prodMk ?_).subtype_mk _
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact Continuous.eval (F := Path ((F.shift 1).base n) ((F.shift 1).base n))
      ((map_continuous p.1.2).comp continuous_snd) continuous_fst
  source' := Subtype.ext (Prod.ext (asPath p.1.1).source
    (ContinuousMap.ext fun s => (asPath (pathOf (T := (F.shift 1).loop) p.1.2 s)).source))
  target' := Subtype.ext (Prod.ext (asPath p.1.1).target
    (ContinuousMap.ext fun s => (asPath (pathOf (T := (F.shift 1).loop) p.1.2 s)).target))

/-- A loop of points of the fibre read as a point of the fibre of the map of loops. -/
def fibreOfLoopPoint {n : ℕ}
    (p : Path ((homotopyFibre (shiftMap i 1)).base n) ((homotopyFibre (shiftMap i 1)).base n)) :
    FibreSpace (loopMap (shiftMap i 1)) n :=
  ⟨(⟨⟨fun t => (p t).1.1, (continuous_fst.comp continuous_subtype_val).comp p.continuous⟩,
      congrArg (fun z => z.1.1) p.source, congrArg (fun z => z.1.1) p.target⟩,
    ⟨fun s => (⟨⟨fun t => (p t).1.2 s,
        (((continuous_snd.comp continuous_subtype_val).comp p.continuous).eval continuous_const)⟩,
        congrArg (fun z => z.1.2 s) p.source, congrArg (fun z => z.1.2 s) p.target⟩ :
          Path ((F.shift 1).base n) ((F.shift 1).base n)),
      Path.continuous_uncurry_iff.1
        ((((continuous_snd.comp continuous_subtype_val).comp p.continuous).comp
          continuous_snd).eval continuous_fst)⟩),
    Path.ext (funext fun t => (p t).2.1), Path.ext (funext fun t => (p t).2.2)⟩

theorem fibreOfLoopPoint_loopOfFibrePoint {n : ℕ} (p : FibreSpace (loopMap (shiftMap i 1)) n) :
    fibreOfLoopPoint i (loopOfFibrePoint i p) = p :=
  Subtype.ext (Prod.ext (Path.ext rfl) (ContinuousMap.ext fun _ => Path.ext rfl))

end Spectrum

open Spectrum

/-- The fibre of the twist of a map goes to the twist of its fibre. -/
def twistFibreToTwist {E F : Spectrum} (i : E ⟶ F) :
    borelFibre (gammaTwistFunctor.map i) ⟶ gammaTwistFunctor.obj (homotopyFibre i) where
  hom :=
    { app := fun n => ⟨(loopOfFibrePoint i : FibreSpace (loopMap (shiftMap i 1)) n → _), by
        refine Path.continuous_uncurry_iff.1 (Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _)
        · exact Continuous.eval (F := Path ((E.shift 1).base n) ((E.shift 1).base n))
            (((fibreProjection (gammaTwistFunctor.map i).hom).app n).continuous.comp continuous_fst)
            continuous_snd
        · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
          have hp : Continuous fun q : FibreSpace (gammaTwistFunctor.map i).hom n => q.1.2 :=
            continuous_snd.comp continuous_subtype_val
          exact Continuous.eval (F := Path ((F.shift 1).base n) ((F.shift 1).base n))
            (Continuous.eval (F := C(I, Path ((F.shift 1).base n) ((F.shift 1).base n)))
              (hp.comp (continuous_fst.comp continuous_fst)) continuous_snd)
            (continuous_snd.comp continuous_fst)⟩
      map_base := fun _ => Path.ext rfl
      comm := fun _ _ _ => Path.ext rfl }
  comm g := Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun p => by
    change loopOfFibrePoint i _ = _
    rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) g.toAdd with hg | hg
    all_goals
      obtain rfl : g = Multiplicative.ofAdd _ := hg ▸ (ofAdd_toAdd g).symm
      exact Path.ext rfl)

/-- The map to the twist of the fibre is one to one on stable homotopy: it has a left inverse. -/
theorem injective_twistFibreToTwist {E F : Spectrum} (i : E ⟶ F) (k : ℤ) :
    Function.Injective (stableHomotopyMap (twistFibreToTwist i).hom k) := by
  let back : ((homotopyFibre i).shift 1).loop ⟶ homotopyFibre (gammaTwistFunctor.map i).hom :=
    { app := fun n => ⟨(fibreOfLoopPoint i : Path _ _ → _), by
        refine (Continuous.prodMk ?_ ?_).subtype_mk _
        · exact Path.continuous_uncurry_iff.1
            ((continuous_fst.comp continuous_subtype_val).comp
              (Continuous.eval (F := Path ((homotopyFibre (shiftMap i 1)).base n)
                ((homotopyFibre (shiftMap i 1)).base n)) continuous_fst continuous_snd))
        · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
          exact Path.continuous_uncurry_iff.1
            (((continuous_snd.comp continuous_subtype_val).comp
              (Continuous.eval (F := Path ((homotopyFibre (shiftMap i 1)).base n)
                ((homotopyFibre (shiftMap i 1)).base n))
                (continuous_fst.comp continuous_fst) continuous_snd)).eval
              (continuous_snd.comp continuous_fst))⟩
      map_base := fun _ => Subtype.ext (Prod.ext (Path.ext rfl)
        (ContinuousMap.ext fun _ => Path.ext rfl))
      comm := fun _ _ _ => Subtype.ext (Prod.ext (Path.ext rfl)
        (ContinuousMap.ext fun _ => Path.ext rfl)) }
  have h : (twistFibreToTwist i).hom ≫ back = 𝟙 _ :=
    Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun p =>
      fibreOfLoopPoint_loopOfFibrePoint i p)
  intro a b e
  have hid : ∀ c,
      stableHomotopyMap back k (stableHomotopyMap (twistFibreToTwist i).hom k c) = c :=
    fun c => (congrFun (stableHomotopyMap_comp (twistFibreToTwist i).hom back k) c).symm.trans
      ((congrArg (fun φ => stableHomotopyMap φ k c) h).trans
        (congrFun (stableHomotopyMap_id (E := (borelFibre (gammaTwistFunctor.map i)).V) k) c))
  exact (hid a).symm.trans ((congrArg (stableHomotopyMap back k) e).trans (hid b))

/-- The stable homotopy of the twist embeds into that of the spectrum. -/
theorem exists_injective_gammaTwistFunctor (E : Spectrum) (k : ℤ) :
    ∃ f : (gammaTwistFunctor.obj E).V.StableHomotopyGroup k → E.StableHomotopyGroup k,
      Function.Injective f := by
  have hk : k + 1 - ((1 : ℕ) : ℤ) = k := by push_cast; ring
  exact ⟨cast (congrArg E.StableHomotopyGroup hk) ∘ E.ofShift 1 _ ∘
      (E.shift 1).loopHomotopyEquiv k,
    (cast_bijective _).injective.comp ((E.shiftHomotopyEquiv 1 _).injective.comp
      ((E.shift 1).loopHomotopyEquiv k).injective)⟩

variable {E F : Spectrum} (i : E ⟶ F)

/-- The fibre of the twist of a map is trivial in a degree in which the map is one to one and, one
degree up, onto. -/
theorem subsingleton_borelFibre_gammaTwist {k : ℤ}
    (hs : Function.Surjective (stableHomotopyMap i (k + 1)))
    (hi : Function.Injective (stableHomotopyMap i k)) :
    Subsingleton ((borelFibre (gammaTwistFunctor.map i)).V.StableHomotopyGroup k) := by
  obtain ⟨f, hf⟩ := exists_injective_gammaTwistFunctor (homotopyFibre i) k
  have := subsingleton_homotopyFibre i hs hi
  exact (hf.comp (injective_twistFibreToTwist i k)).subsingleton

/-- The reflection negates the stable homotopy of the fibre of the twist of a map. -/
theorem stableHomotopyMap_borelFibre_gammaTwist {g : TwoGroup} (hg : g ≠ 1) {k : ℤ}
    (c : (borelFibre (gammaTwistFunctor.map i)).V.StableHomotopyGroup k) :
    stableHomotopyMap ((borelFibre (gammaTwistFunctor.map i)).ρ g) k c = -c := by
  refine injective_twistFibreToTwist i k ((stableHomotopyMap_hom_ρ _ g c).trans ?_)
  refine (stableHomotopyMap_gammaTwist_trivialBorel _ hg _).trans ?_
  exact (map_neg (AddMonoidHom.mk' _ (stableHomotopyMap_add (twistFibreToTwist i).hom)) c).symm

/-- The cone of the twist of a map is trivial in a degree in which the map is onto and, one
degree down, one to one. -/
theorem subsingleton_borelCofibre_gammaTwist {k : ℤ}
    (hs : Function.Surjective (stableHomotopyMap i k))
    (hi : Function.Injective (stableHomotopyMap i (k - 1))) :
    Subsingleton ((borelCofibre (gammaTwistFunctor.map i)).V.StableHomotopyGroup k) := by
  have hk : k - 1 + 1 = k := sub_add_cancel k 1
  have : Subsingleton ((homotopyFibre (gammaTwistFunctor.map i).hom).StableHomotopyGroup (k - 1)) :=
    subsingleton_borelFibre_gammaTwist i (hk.symm ▸ hs) hi
  have h := Function.Bijective.surjective
    (fibreToCofibreLoop_mem (gammaTwistFunctor.map i).hom (k - 1))
  have : Subsingleton ((borelCofibre (gammaTwistFunctor.map i)).V.loop.StableHomotopyGroup
      (k - 1)) := h.subsingleton
  have h₂ :=
    ((borelCofibre (gammaTwistFunctor.map i)).V.loopHomotopyEquiv (k - 1)).symm.subsingleton
  exact hk ▸ h₂

/-- The reflection negates the stable homotopy of the cone of the twist of a map. -/
theorem stableHomotopyMap_borelCofibre_gammaTwist {g : TwoGroup} (hg : g ≠ 1) {k : ℤ}
    (c : (borelCofibre (gammaTwistFunctor.map i)).V.StableHomotopyGroup k) :
    stableHomotopyMap ((borelCofibre (gammaTwistFunctor.map i)).ρ g) k c = -c := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, (sub_add_cancel k 1).symm⟩
  let φ := (gammaTwistFunctor.map i).hom
  let e : (cofibre φ).loop.StableHomotopyGroup j →+ (cofibre φ).StableHomotopyGroup (j + 1) :=
    AddMonoidHom.mk' ((cofibre φ).loopHomotopyEquiv j) fun a b => loopHomotopyEquiv_add a b
  obtain ⟨d, rfl⟩ := ((cofibre φ).loopHomotopyEquiv j).surjective c
  obtain ⟨b, rfl⟩ := (fibreToCofibreLoop_mem φ j).2 d
  refine (loopHomotopyEquiv_map _ _).symm.trans ?_
  refine (congrArg e (stableHomotopyMap_square (fibreMap_comp_fibreToCofibreLoop
    ((gammaTwistFunctor.obj E).ρ g) ((gammaTwistFunctor.obj F).ρ g)
    ((gammaTwistFunctor.map i).comm g).symm) j b).symm).trans ?_
  refine (congrArg (fun z => e (stableHomotopyMap (fibreToCofibreLoop φ) j z))
    (stableHomotopyMap_borelFibre_gammaTwist i hg b)).trans ?_
  exact map_neg (e.comp (AddMonoidHom.mk' _ (stableHomotopyMap_add (fibreToCofibreLoop φ)))) b

namespace IsAndersonDual

variable {J : Spectrum}

/-- The Anderson dual has no stable homotopy in degree minus one: that of the complex numbers is
trivial there and the exponential is onto. -/
theorem subsingleton_neg_one (hJ : IsAndersonDual J) :
    Subsingleton (J.StableHomotopyGroup (-1)) := by
  obtain ⟨H, K, e, ι, θ, hH, hK, he, ⟨i⟩⟩ := hJ
  refine @Equiv.subsingleton _ _ ((stableHomotopyFunctor (-1)).mapIso i).toEquiv
    (subsingleton_homotopyFibre_of_surjective (hH.2.2 (-1) (by norm_num)) ?_)
  show Function.Surjective (stableHomotopyMap e 0)
  intro d
  obtain ⟨z, hz⟩ : ∃ z : ℂ, Complex.exp z = ((θ d).toMul : ℂ) :=
    ⟨Complex.log ((θ d).toMul : ℂ), Complex.exp_log (Units.ne_zero _)⟩
  obtain ⟨c, rfl⟩ := hH.2.1.2 z
  exact ⟨c, (bijective_of_characters hK.1 hK.2).1
    (Additive.toMul.injective (Units.ext ((he c).trans hz)))⟩

/-- The theory target has no stable homotopy in degree `n`. -/
theorem subsingleton_shift (hJ : IsAndersonDual J) (n : ℕ) :
    Subsingleton ((J.shift (n + 1)).StableHomotopyGroup n) := by
  have := hJ.subsingleton_neg_one
  have h := (J.shiftHomotopyEquiv (n + 1) n)
  rw [show (n : ℤ) - ((n + 1 : ℕ) : ℤ) = -1 by push_cast; ring] at h
  exact h.subsingleton

end IsAndersonDual

end StableHomotopy

end Canon

end
