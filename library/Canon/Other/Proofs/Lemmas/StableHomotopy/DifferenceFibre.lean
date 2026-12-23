import Canon.Other.Proofs.Lemmas.StableHomotopy.FibreMap
import Canon.Other.Proofs.Lemmas.StableHomotopy.ReverseLoop
import Canon.Other.Proofs.StableHomotopy.BorelSpectrum

/-!
# The fibre of the difference of an involution

Concatenation of two maps to a loop spectrum adds them on stable homotopy. For a spectrum with an
action of the group of two elements the fibre of `p ↦ p · (g p)⁻¹` on its loops is functorial and
turns Borel equivalences into stable ones, so it is an invariant of Borel homotopy classes.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open scoped unitInterval Topology
open CategoryTheory Topology.Homotopy

namespace Spectrum

variable {G E : Spectrum}

/-- The concatenation of two maps to a loop spectrum, level by level. -/
def loopConcat (a b : G ⟶ E.loop) : G ⟶ E.loop where
  app n := ⟨fun p => (asPath (a.app n p)).trans (asPath (b.app n p)),
    Continuous.path_trans (a.app n).continuous (b.app n).continuous⟩
  map_base n := by
    show (asPath (a.app n (G.base n))).trans (asPath (b.app n (G.base n))) = Path.refl _
    rw [show asPath (a.app n (G.base n)) = Path.refl _ from a.map_base n,
      show asPath (b.app n (G.base n)) = Path.refl _ from b.map_base n, Path.refl_trans_refl]
  comm n t p := by
    show (asPath (a.app (n + 1) _)).trans (asPath (b.app (n + 1) _)) =
      E.structureLoop (t, (asPath (a.app n p)).trans (asPath (b.app n p)))
    rw [show asPath (a.app (n + 1) (G.structureMap n (t, p))) = E.structureLoop (t, a.app n p) from
        a.comm n t p,
      show asPath (b.app (n + 1) (G.structureMap n (t, p))) = E.structureLoop (t, b.app n p) from
        b.comm n t p]
    ext s
    simp only [loop_structureMap_apply, Path.trans_apply]
    split_ifs <;> rfl

/-- Concatenation of maps adds on stable homotopy. -/
theorem stableHomotopyMap_loopConcat (a b : G ⟶ E.loop) {k : ℤ} (c : G.StableHomotopyGroup k) :
    stableHomotopyMap (loopConcat a b) k c =
      stableHomotopyMap a k c + stableHomotopyMap b k c := by
  obtain ⟨N₀, hN⟩ := exists_rep_at c
  have h₀ : ((((N₀ + (1 - k).toNat : ℕ) : ℤ) + k - 1).toNat + 1 : ℕ) =
      ((N₀ + (1 - k).toNat : ℕ) : ℤ) + k := by omega
  obtain ⟨f, rfl⟩ := hN _ _ h₀ (Nat.le_add_right _ _)
  generalize (((N₀ + (1 - k).toNat : ℕ) : ℤ) + k - 1).toNat = d at h₀ f ⊢
  generalize N₀ + (1 - k).toNat = n at h₀ f ⊢
  have h : ((d + 2 : ℕ) : ℤ) = n + (k + 1) := by push_cast at h₀ ⊢; omega
  apply (E.loopHomotopyEquiv k).injective
  rw [loopHomotopyEquiv_add]
  let q : HomotopyGroup.Pi (d + 2) (E.space n) (E.base n) :=
    Quotient.mk _ (E.deloop (mapLoop b f))
  let p : HomotopyGroup.Pi (d + 2) (E.space n) (E.base n) :=
    Quotient.mk _ (E.deloop (mapLoop a f))
  refine Eq.trans (b := stageClass h (q * p)) ?_ ((stageClass_mul h q p).trans (add_comm _ _))
  refine (congrArg (stageClass h) (Quotient.sound (homotopic_of_eq
    (g := GenLoop.transAt (Fin.last (d + 1)) (E.deloop (mapLoop a f)) (E.deloop (mapLoop b f)))
      (GenLoop.ext _ _ fun y => ?_)))).trans
    (congrArg (stageClass h) HomotopyGroup.mul_spec.symm)
  show ((asPath (a.app n (f (Fin.init y)))).trans (asPath (b.app n (f (Fin.init y)))))
    (y (Fin.last (d + 1))) = _
  simp only [GenLoop.transAt, GenLoop.coe_copy, Path.trans_apply]
  have hi : ∀ v, Fin.init (Function.update y (Fin.last (d + 1)) v) = Fin.init y :=
    fun v => Fin.init_update_last _ _
  split_ifs <;>
  · show _ = asPath _ _
    rw [hi, Function.update_self, Set.projIcc_of_mem]
    all_goals rfl

end Spectrum

open Spectrum

/-- The difference of a loop and the reversed image of it under the involution. -/
def loopDifference (X : BorelSpectrum TwoGroup) : X.V.loop ⟶ X.V.loop :=
  loopConcat (𝟙 _)
    (loopMap (show X.V ⟶ X.V from X.ρ (Multiplicative.ofAdd 1)) ≫ X.V.reverse)

/-- The difference is natural in equivariant maps. -/
theorem loopDifference_natural {X Y : BorelSpectrum TwoGroup} (f : X ⟶ Y) :
    loopDifference X ≫ loopMap f.hom = loopMap f.hom ≫ loopDifference Y := by
  refine Hom.ext (funext fun n => ContinuousMap.ext fun p => Path.ext (funext fun s => ?_))
  show f.hom.app n ((_ : Path (X.V.base n) (X.V.base n)).trans _ s) = Path.trans _ _ s
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · rfl
  · exact DFunLike.congr_fun (congrArg (fun w : X.V ⟶ Y.V => w.app n)
      (f.comm (Multiplicative.ofAdd 1))) _

/-- The fibre of the difference of the involution, as a functor. -/
def differenceFibre : BorelSpectrum TwoGroup ⥤ Spectrum where
  obj X := homotopyFibre (loopDifference X)
  map f := fibreMap (loopMap f.hom) (loopMap f.hom) (loopDifference_natural f)
  map_id _ := Hom.ext (funext fun _ => ContinuousMap.ext fun _ =>
    Subtype.ext (Prod.ext (Path.ext rfl) (ContinuousMap.ext fun _ => Path.ext rfl)))
  map_comp _ _ := Hom.ext (funext fun _ => ContinuousMap.ext fun _ =>
    Subtype.ext (Prod.ext (Path.ext rfl) (ContinuousMap.ext fun _ => Path.ext rfl)))

/-- The fibre of the difference takes Borel equivalences to stable equivalences. -/
theorem differenceFibre_mem {X Y : BorelSpectrum TwoGroup} {f : X ⟶ Y}
    (h : borelEquivalences TwoGroup f) : stableEquivalences (differenceFibre.map f) :=
  fibreMap_mem (loopDifference_natural f) (loopMap_mem h) (loopMap_mem h)

/-- The stable homotopy of the fibre of the difference on Borel homotopy classes. -/
def differenceHomotopy (k : ℤ) : BorelHomotopyCategory TwoGroup ⥤ Type :=
  Localization.Construction.lift (differenceFibre ⋙ stableEquivalences.Q ⋙ stableHomotopyFunctor k)
    fun _ _ f h => by
      have := MorphismProperty.Q_inverts _ _ (differenceFibre_mem (f := f) h)
      exact Functor.map_isIso (stableHomotopyFunctor k)
        (stableEquivalences.Q.map (differenceFibre.map f))

/-- Maps of one Borel homotopy class agree on the stable homotopy of the fibres. -/
theorem differenceFibre_congr {X Y : BorelSpectrum TwoGroup} {f g : X ⟶ Y}
    (h : (borelEquivalences TwoGroup).Q.map f = (borelEquivalences TwoGroup).Q.map g) {k : ℤ}
    (c : (differenceFibre.obj X).StableHomotopyGroup k) :
    stableHomotopyMap (differenceFibre.map f) k c =
      stableHomotopyMap (differenceFibre.map g) k c := by
  let W : BorelHomotopyCategory TwoGroup := (borelEquivalences TwoGroup).Q.obj X
  let c' : (differenceHomotopy k).obj W := c
  have e : ∀ φ : X ⟶ Y, ((differenceHomotopy k).map
      ((borelEquivalences TwoGroup).Q.map φ) : _) c' =
        stableHomotopyMap (differenceFibre.map φ) k c := fun φ => by
    refine Eq.trans ?_ (inducedMap_Q _ k c)
    exact ConcreteCategory.congr_hom (Category.id_comp
      ((stableHomotopyFunctor k).map (stableEquivalences.Q.map (differenceFibre.map φ)))) c
  exact (e f).symm.trans ((congrArg (fun w => ((differenceHomotopy k).map w : _) c') h).trans (e g))

end StableHomotopy

end Canon

end
