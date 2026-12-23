import Canon.Other.Proofs.Lemmas.StableHomotopy.LoopSpan
import Canon.Other.Proofs.Lemmas.StableHomotopy.RestrictionBijection
import Canon.Other.Proofs.Lemmas.StableHomotopy.TwistClasses
import Canon.Other.Proofs.Lemmas.StableHomotopy.TwistCofibre
import Canon.Other.Proofs.Lemmas.StableHomotopy.TwistLoop

/-!
# Vanishing of classes into twisted targets

Let `φ : A ⟶ B` be a map of Borel spectra whose cone, or fibre, has no stable homotopy below a
degree and has a group in that degree negated by some element, and let `W` be a target without
stable homotopy above that degree and with a torsion-free group in it fixed by that element.
Then a class into `W` vanishes as soon as it does on `A`, respectively extends from `A` to `B`.
Composed with a map `p : W ⟶ Y` with trivial kernel on classes from `A`, this gives the same for the
classes into `Y` that lift along `p`.

## Main statements

* `Canon.StableHomotopy.subsingleton_borelClasses_of_neg_of_fixed`
* `Canon.StableHomotopy.eq_trivial_of_lift`
* `Canon.StableHomotopy.exists_extension_of_lift`
* `Canon.StableHomotopy.subsingleton_borelClasses_cofibre_gammaTwist`
* `Canon.StableHomotopy.subsingleton_borelClasses_fibre_gammaTwist`
* `Canon.StableHomotopy.exists_extension_of_forget`
* `Canon.StableHomotopy.eq_trivial_of_forget_of_restrict`
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory Spectrum
open StableSymmetryType.Splitting (trivialBorelMap)

variable {G : Type} [Group G] [Finite G] {A B W Y : BorelSpectrum G}

/-- A source whose bottom group is negated by an element has one class of maps to a target whose
top group, in the same degree, is torsion-free and fixed by that element. -/
theorem subsingleton_borelClasses_of_neg_of_fixed {X T : BorelSpectrum G} {m : ℕ} (g : G)
    (hX : ∀ k < (m : ℤ), Subsingleton (X.V.StableHomotopyGroup k))
    (hT : ∀ k > (m : ℤ), Subsingleton (T.V.StableHomotopyGroup k))
    (hneg : ∀ c : X.V.StableHomotopyGroup m, stableHomotopyMap (X.ρ g) m c = -c)
    (hfix : ∀ d : T.V.StableHomotopyGroup m, stableHomotopyMap (T.ρ g) m d = d)
    (htor : ∀ d : T.V.StableHomotopyGroup m, d + d = 0 → d = 0) :
    Subsingleton (BorelHomotopyClasses X T) :=
  subsingleton_borelClasses_of_hom hX hT fun f hf => AddMonoidHom.ext fun c => htor (f c) <| by
    have h := hf g c
    rw [hneg c, map_neg, hfix] at h
    exact (congrArg (· + f c) h.symm).trans (neg_add_cancel (f c))

/-- A class that lifts to a target with one class on the cone of `φ` vanishes as soon as it does
on the source of `φ`, when only the trivial lift there is sent to the trivial class. -/
theorem eq_trivial_of_lift (φ : A ⟶ B) (p : W ⟶ Y)
    (hC : Subsingleton (BorelHomotopyClasses (borelCofibre φ) W))
    (hp : ∀ w : BorelHomotopyClasses A W, w ≫ (borelEquivalences G).Q.map p =
      (borelEquivalences G).Q.map (trivialBorelMap A Y) →
        w = (borelEquivalences G).Q.map (trivialBorelMap A W))
    {u : BorelHomotopyClasses B Y} {v : BorelHomotopyClasses B W}
    (hv : v ≫ (borelEquivalences G).Q.map p = u)
    (hu : (borelEquivalences G).Q.map φ ≫ u =
      (borelEquivalences G).Q.map (trivialBorelMap A Y)) :
    u = (borelEquivalences G).Q.map (trivialBorelMap B Y) := by
  have hA : (borelEquivalences G).Q.map φ ≫ v =
      (borelEquivalences G).Q.map (trivialBorelMap A W) := by
    refine hp _ ?_
    rw [Category.assoc, hv, hu]
  obtain ⟨w, hw⟩ := exists_factor_borelCofibreInclusion φ v hA
  rw [← hv, ← hw, hC.elim w ((borelEquivalences G).Q.map (trivialBorelMap _ _)),
    comp_Q_trivialBorelMap, Q_trivialBorelMap_comp]

/-- A class that lifts to a target with one class on the fibre of `φ` extends along `φ`. -/
theorem exists_extension_of_lift (φ : A ⟶ B) (p : W ⟶ Y)
    (hF : Subsingleton (BorelHomotopyClasses (borelFibre φ) W))
    {u : BorelHomotopyClasses A Y} {v : BorelHomotopyClasses A W}
    (hv : v ≫ (borelEquivalences G).Q.map p = u) :
    ∃ e : BorelHomotopyClasses B Y, (borelEquivalences G).Q.map φ ≫ e = u := by
  obtain ⟨w, hw⟩ := exists_comp_eq_of_borelFibreProjection φ v (hF.elim _ _)
  refine ⟨w ≫ (borelEquivalences G).Q.map p, ?_⟩
  rw [← Category.assoc, hw, hv]

section Twist

variable {C M : Spectrum} (i : C ⟶ M) {T : BorelSpectrum TwoGroup} {m : ℕ} {g : TwoGroup}
  (hg : g ≠ 1) (hT : ∀ k > (m : ℤ), Subsingleton (T.V.StableHomotopyGroup k))
  (hfix : ∀ d : T.V.StableHomotopyGroup m, stableHomotopyMap (T.ρ g) m d = d)
  (htor : ∀ d : T.V.StableHomotopyGroup m, d + d = 0 → d = 0)

include hg hT hfix htor

/-- The cone of the twist of a map that is onto below degree `m` and one to one one degree below
that has one class of maps to a target with top degree `m`, torsion-free and fixed there. -/
theorem subsingleton_borelClasses_cofibre_gammaTwist
    (hs : ∀ k < (m : ℤ), Function.Surjective (stableHomotopyMap i k))
    (hi : ∀ k < (m : ℤ) - 1, Function.Injective (stableHomotopyMap i k)) :
    Subsingleton (BorelHomotopyClasses (borelCofibre (gammaTwistFunctor.map i)) T) :=
  subsingleton_borelClasses_of_neg_of_fixed g
    (fun k hk => subsingleton_borelCofibre_gammaTwist i (hs k hk) (hi _ (by omega)))
    hT (fun c => stableHomotopyMap_borelCofibre_gammaTwist i hg c) hfix htor

/-- The fibre of the twist of a map that is one to one below degree `m` and onto up to it has one
class of maps to a target with top degree `m`, torsion-free and fixed there. -/
theorem subsingleton_borelClasses_fibre_gammaTwist
    (hs : ∀ k ≤ (m : ℤ), Function.Surjective (stableHomotopyMap i k))
    (hi : ∀ k < (m : ℤ), Function.Injective (stableHomotopyMap i k)) :
    Subsingleton (BorelHomotopyClasses (borelFibre (gammaTwistFunctor.map i)) T) :=
  subsingleton_borelClasses_of_neg_of_fixed g
    (fun k hk => subsingleton_borelFibre_gammaTwist i (hs _ (by omega)) (hi k hk))
    hT (fun c => stableHomotopyMap_borelFibre_gammaTwist i hg c) hfix htor

end Twist

section TwistLoop

variable {U : Spectrum}

/-- The stable homotopy of the twist maps one to one and additively to that of the spectrum. -/
theorem exists_injective_hom_gammaTwist (E : Spectrum) (k : ℤ) :
    ∃ f : (gammaTwistFunctor.obj E).V.StableHomotopyGroup k →+ E.StableHomotopyGroup k,
      Function.Injective f := by
  have h : ∃ f : (gammaTwistFunctor.obj E).V.StableHomotopyGroup k →+
      E.StableHomotopyGroup (k + 1 - ((1 : ℕ) : ℤ)), Function.Injective f :=
    ⟨AddMonoidHom.mk' (fun c => E.ofShift 1 _ ((E.shift 1).loopHomotopyEquiv k c))
      fun a b => (congrArg (E.ofShift 1 _) (loopHomotopyEquiv_add a b)).trans (ofShift_add _ _),
      (E.shiftHomotopyEquiv 1 _).injective.comp ((E.shift 1).loopHomotopyEquiv k).injective⟩
  rwa [show k + 1 - ((1 : ℕ) : ℤ) = k by push_cast; ring] at h

/-- Twisted loops of a twist are trivial where the spectrum is, one degree up. -/
theorem subsingleton_twistLoop_gammaTwist {k : ℤ}
    (h : Subsingleton (U.StableHomotopyGroup (k + 1))) :
    Subsingleton ((twistLoop (gammaTwistFunctor.obj U)).V.StableHomotopyGroup k) := by
  obtain ⟨f, hf⟩ := exists_injective_hom_gammaTwist U (k + 1)
  exact (hf.comp ((gammaTwistFunctor.obj U).V.loopHomotopyEquiv k).injective).subsingleton

/-- Twisted loops of a twist have no element of order two where the spectrum has none, one degree
up. -/
theorem eq_zero_of_add_self_twistLoop_gammaTwist {k : ℤ}
    (h : ∀ d : U.StableHomotopyGroup (k + 1), d + d = 0 → d = 0)
    (c : (twistLoop (gammaTwistFunctor.obj U)).V.StableHomotopyGroup k) (hc : c + c = 0) :
    c = 0 := by
  obtain ⟨f, hf⟩ := exists_injective_hom_gammaTwist U (k + 1)
  let e := f.comp (AddMonoidHom.mk' ((gammaTwistFunctor.obj U).V.loopHomotopyEquiv k)
    fun a b => loopHomotopyEquiv_add a b)
  have he : Function.Injective e :=
    hf.comp ((gammaTwistFunctor.obj U).V.loopHomotopyEquiv k).injective
  exact he ((h (e c) ((map_add e c c).symm.trans (hc ▸ map_zero e))).trans (map_zero e).symm)

/-- The reflection fixes the stable homotopy of twisted loops of a twist: it negates it twice. -/
theorem stableHomotopyMap_twistLoop_gammaTwist {g : TwoGroup} (hg : g ≠ 1) {k : ℤ}
    (c : (twistLoop (gammaTwistFunctor.obj U)).V.StableHomotopyGroup k) :
    stableHomotopyMap ((twistLoop (gammaTwistFunctor.obj U)).ρ g) k c = c := by
  let V := (gammaTwistFunctor.obj U).V
  let e := AddMonoidHom.mk' (V.loopHomotopyEquiv k) fun a b => loopHomotopyEquiv_add a b
  refine (congrFun (stableHomotopyMap_comp _ (reflectLoop V g) k) c).trans ?_
  have hr : reflectLoop V g = V.reverse := if_neg fun h => hg (Multiplicative.toAdd.injective h)
  rw [hr]
  refine (stableHomotopyMap_reverse _).trans ?_
  refine neg_eq_iff_eq_neg.2 ((V.loopHomotopyEquiv k).injective ?_)
  refine (loopHomotopyEquiv_map _ c).trans ?_
  exact (stableHomotopyMap_gammaTwist_trivialBorel U hg _).trans (map_neg e c).symm

end TwistLoop

section LoopsOfTwist

open scoped unitInterval

/-- A double loop with its coordinates exchanged. -/
def loopsOfTwistPath (T : Spectrum) (j : ℕ) (z : (gammaTwistFunctor.obj T.loop).V.space j × I) :
    (gammaTwistFunctor.obj T).V.space j :=
  ({ toFun := fun a => asPath (E := T) (asPath (E := T.loop.shift 1) z.1 a) z.2
     continuous_toFun := Continuous.eval (F := Path (T.base (1 + j)) (T.base (1 + j)))
       (asPath (E := T.loop.shift 1) z.1).continuous continuous_const
     source' := by rw [(asPath (E := T.loop.shift 1) z.1).source]; rfl
     target' := by rw [(asPath (E := T.loop.shift 1) z.1).target]; rfl } :
    Path ((T.shift 1).base j) ((T.shift 1).base j))

/-- Exchanging the coordinates is continuous. -/
theorem continuous_loopsOfTwistPath (T : Spectrum) (j : ℕ) :
    Continuous (loopsOfTwistPath T j) :=
  Path.continuous_uncurry_iff.1
    (Continuous.eval (f := fun q : ((gammaTwistFunctor.obj T.loop).V.space j × I) × I =>
        asPath (E := T) (asPath (E := T.loop.shift 1) q.1.1 q.2))
      (Continuous.eval (f := fun q : ((gammaTwistFunctor.obj T.loop).V.space j × I) × I =>
          asPath (E := T.loop.shift 1) q.1.1)
        (continuous_fst.comp continuous_fst) continuous_snd) (continuous_snd.comp continuous_fst))

/-- The twist of loops as the loops of the twist, the action on the values. -/
def loopsOfTwist (T : Spectrum) :
    gammaTwistFunctor.obj T.loop ⟶ borelLoop (gammaTwistFunctor.obj T) where
  hom :=
    { app := fun j => ⟨fun q : (gammaTwistFunctor.obj T.loop).V.space j =>
          ({ toFun := fun v => loopsOfTwistPath T j (q, v)
             continuous_toFun :=
               (continuous_loopsOfTwistPath T j).comp (continuous_const.prodMk continuous_id)
             source' := Path.ext (funext fun _ => (asPath (E := T) _).source)
             target' := Path.ext (funext fun _ => (asPath (E := T) _).target) } :
            Path ((gammaTwistFunctor.obj T).V.base j) ((gammaTwistFunctor.obj T).V.base j)),
          Path.continuous_uncurry_iff.1 (continuous_loopsOfTwistPath T j)⟩
      map_base := fun _ => Path.ext (funext fun _ => Path.ext (funext fun _ => rfl))
      comm := fun _ _ _ => Path.ext (funext fun _ => Path.ext (funext fun _ => rfl)) }
  comm g := Spectrum.Hom.ext (funext fun j => ContinuousMap.ext fun q =>
    Path.ext (funext fun v => by
      rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) g.toAdd with hg | hg
      all_goals
        obtain rfl : g = Multiplicative.ofAdd _ := hg ▸ (ofAdd_toAdd g).symm
        exact Path.ext rfl))

/-- It undoes the exchange of coordinates in the other direction. -/
theorem swapLoops_comp_loopsOfTwist (T : Spectrum) :
    swapLoops T ≫ (loopsOfTwist T).hom = 𝟙 _ :=
  Spectrum.Hom.ext (funext fun _ => ContinuousMap.ext fun _ =>
    Path.ext (funext fun _ => Path.ext (funext fun _ => rfl)))

/-- Every underlying class from a twist to the loops of a twist is that of an equivariant one. -/
theorem surjective_borelForgetClasses_loopTwist (E T : Spectrum) :
    Function.Surjective fun v : BorelHomotopyClasses (gammaTwistFunctor.obj E)
      (borelLoop (gammaTwistFunctor.obj T)) => borelForgetClasses.map v := by
  intro w
  obtain ⟨u, hu⟩ := surjective_borelForgetClasses_twist (E := E) (F := T.loop)
    (w ≫ stableEquivalences.Q.map (swapLoops T))
  refine ⟨u ≫ (borelEquivalences TwoGroup).Q.map (loopsOfTwist T), ?_⟩
  refine (borelForgetClasses.map_comp _ _).trans
    ((congrArg₂ (· ≫ ·) hu (borelForgetClasses_map_Q _)).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (w ≫ ·) ?_).trans (Category.comp_id _))
  exact (stableEquivalences.Q.map_comp _ _).symm.trans
    ((congrArg _ (swapLoops_comp_loopsOfTwist T)).trans (stableEquivalences.Q.map_id _))

end LoopsOfTwist

section Twists

variable {C M U : Spectrum} (i : C ⟶ M) {m : ℕ}
  (hU : ∀ k > (m : ℤ) + 1, Subsingleton (U.StableHomotopyGroup k))
  (htor : ∀ d : U.StableHomotopyGroup ((m : ℤ) + 1), d + d = 0 → d = 0)

include hU htor

/-- A class of twists that forgets to the trivial one extends along the twist of a map that is one
to one below degree `m` and onto up to it, when the target has top degree `m + 1` and no element
of order two there. -/
theorem exists_extension_of_forget
    (hs : ∀ k ≤ (m : ℤ), Function.Surjective (stableHomotopyMap i k))
    (hi : ∀ k < (m : ℤ), Function.Injective (stableHomotopyMap i k))
    {u : BorelHomotopyClasses (gammaTwistFunctor.obj C) (gammaTwistFunctor.obj U)}
    (hf : borelForgetClasses.map u = stableEquivalences.Q.map (Spectrum.trivialMap _ _)) :
    ∃ e : BorelHomotopyClasses (gammaTwistFunctor.obj M) (gammaTwistFunctor.obj U),
      (borelEquivalences TwoGroup).Q.map (gammaTwistFunctor.map i) ≫ e = u := by
  obtain ⟨g, hg⟩ := exists_ne (1 : TwoGroup)
  obtain ⟨v, hv⟩ := exists_comp_twistEval u hf
  exact exists_extension_of_lift (gammaTwistFunctor.map i) (twistEval (gammaTwistFunctor.obj U))
    (subsingleton_borelClasses_fibre_gammaTwist i hg
      (fun k hk => subsingleton_twistLoop_gammaTwist (hU _ (by omega)))
      (stableHomotopyMap_twistLoop_gammaTwist hg)
      (eq_zero_of_add_self_twistLoop_gammaTwist htor) hs hi) hv

/-- A class of twists that forgets to the trivial one vanishes as soon as its restriction along
the twist of a map does that is onto below degree `m` and one to one one degree below that, when
the target has top degree `m + 1` and no element of order two there. -/
theorem eq_trivial_of_forget_of_restrict
    (hs : ∀ k < (m : ℤ), Function.Surjective (stableHomotopyMap i k))
    (hi : ∀ k < (m : ℤ) - 1, Function.Injective (stableHomotopyMap i k))
    {u : BorelHomotopyClasses (gammaTwistFunctor.obj M) (gammaTwistFunctor.obj U)}
    (hf : borelForgetClasses.map u = stableEquivalences.Q.map (Spectrum.trivialMap _ _))
    (hr : (borelEquivalences TwoGroup).Q.map (gammaTwistFunctor.map i) ≫ u =
      (borelEquivalences TwoGroup).Q.map (trivialBorelMap _ _)) :
    u = (borelEquivalences TwoGroup).Q.map (trivialBorelMap _ _) := by
  obtain ⟨g, hg⟩ := exists_ne (1 : TwoGroup)
  obtain ⟨v, hv⟩ := exists_comp_twistEval u hf
  exact eq_trivial_of_lift (gammaTwistFunctor.map i) (twistEval (gammaTwistFunctor.obj U))
    (subsingleton_borelClasses_cofibre_gammaTwist i hg
      (fun k hk => subsingleton_twistLoop_gammaTwist (hU _ (by omega)))
      (stableHomotopyMap_twistLoop_gammaTwist hg)
      (eq_zero_of_add_self_twistLoop_gammaTwist htor) hs hi)
    (eq_trivial_of_comp_twistEval (surjective_borelForgetClasses_loopTwist C U)) hv hr

end Twists

end StableHomotopy

end Canon

end
