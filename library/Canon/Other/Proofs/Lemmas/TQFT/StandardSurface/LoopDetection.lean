import Canon.Other.Proofs.Lemmas.CharacterVariety.CharacterRigidity.IntegralPair
import Canon.Other.Proofs.Lemmas.CharacterVariety.HandlebodyDensity.LowGenus
import Canon.Other.Proofs.Lemmas.GroupTheory.SurfaceGroupPairs
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Action
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.PuncturedPlane

/-!
# Detection of loops of the standard surface in the free group of the upper loops

Killing the loops across the holes maps the fundamental group of the standard surface to the free
group on the upper loops. A non-trivial loop class is not killed by all the composites of this map
with the twists: the representations that factor through them are dense in the character variety,
and some representation of the surface group separates the class from the identity.

## Main results

* `Canon.StandardSurface.exists_upperHom`: the map to the free group;
* `Canon.StandardSurface.exists_map_loopAction_ne_one`: the detection.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff MatrixGroups Topology
open Canon.CharacterVariety Canon.CharacterVariety.HandlebodyDensity Canon.SurfaceWord

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g : ℕ}

/-- The homomorphism to the free group on the upper loops that kills the loops across the
holes. -/
theorem exists_upperHom (g : ℕ) :
    ∃ W : FundamentalGroup (Surface g) (base g) →* FreeGroup (Fin g), ∀ k : Fin g,
      W ((loops g).x k) = FreeGroup.of k ∧ W ((loops g).s k) = 1 := by
  obtain ⟨f, hf⟩ := exists_planeHom (g := g)
    fun k => if h : k < g then FreeGroup.of (⟨k, h⟩ : Fin g) else 1
  exact ⟨f.comp (FundamentalGroup.mapOfEq (planeMap g) rfl), fun k =>
    ⟨(hf k k.2).1.trans (dif_pos k.2), (hf k k.2).2⟩⟩

/-- A representation that kills the loops across the holes, after a diffeomorphism realising a
sequence of twists, is a twisted handlebody representation. -/
theorem map_loopAction_presentation_of {G : Type*} [Group G]
    (T : FundamentalGroup (Surface g) (base g) →* G) {X : ℕ → G}
    (hT : ∀ k < g, T ((loops g).x k) = X k ∧ T ((loops g).s k) = 1) {L : List Twist}
    (hL : ∀ τ ∈ L, τ.Valid g) {φ : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g}
    {hb : φ (base g) = base g}
    (hx : ∀ k < g, loopAction φ hb ((loops g).x k) = (Twist.seq g L (loops g)).x k)
    (hs : ∀ k < g, loopAction φ hb ((loops g).s k) = (Twist.seq g L (loops g)).s k)
    (x : Fin g × Fin 2) :
    T (loopAction φ hb (presentation g (PresentedGroup.of x))) =
      (Twist.seq g L (Tuple.handlebody X)).standard g x := by
  have hof : presentation g (PresentedGroup.of x) = (loops g).standard g x := by
    unfold presentation representationOfTuple
    exact PresentedGroup.toGroup.of _
  rw [hof]
  show ((T.comp (loopAction φ hb) : _ → _) ∘ (loops g).standard g) x = _
  rw [← Tuple.standard_map]
  refine congrFun (Tuple.standard_congr (fun i hi => ?_) fun i hi => ?_) x
  · show T (loopAction φ hb ((loops g).x i)) = _
    rw [hx i hi]
    show ((Twist.seq g L (loops g)).map T).x i = _
    rw [← Twist.seq_map]
    exact (Twist.seq_congr hL (fun k hk => (hT k hk).1) fun k hk => (hT k hk).2).1 i hi
  · show T (loopAction φ hb ((loops g).s i)) = _
    rw [hs i hi]
    show ((Twist.seq g L (loops g)).map T).s i = _
    rw [← Twist.seq_map]
    exact (Twist.seq_congr hL (fun k hk => (hT k hk).1) fun k hk => (hT k hk).2).2 i hi

/-- A non-trivial loop class has, after an orientation preserving diffeomorphism that is the
identity near the base point, a non-trivial image in the free group of the upper loops. -/
theorem exists_map_loopAction_ne_one
    {W : FundamentalGroup (Surface g) (base g) →* FreeGroup (Fin g)}
    (hW : ∀ k : Fin g, W ((loops g).x k) = FreeGroup.of k ∧ W ((loops g).s k) = 1)
    {γ : FundamentalGroup (Surface g) (base g)} (hγ : γ ≠ 1) :
    ∃ (φ : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g) (hb : φ (base g) = base g),
      IsOrientationPreserving (StandardCollar.orientation g) (StandardCollar.orientation g) φ ∧
        ⇑φ =ᶠ[𝓝 (base g)] id ∧ W (loopAction φ hb γ) ≠ 1 := by
  by_contra! hall
  obtain ⟨w, rfl⟩ := presentation_surjective γ
  have hw : w ≠ 1 := fun h => hγ (by rw [h, map_one])
  obtain ⟨f, hf⟩ := exists_hom_freeGroup_orientableWord g hw
  obtain ⟨σ, hσ⟩ := CharacterRigidity.exists_injective_freeGroup (Fin 2)
  let ρ : PresentedGroup {orientableWord g} →* SL(2, ℂ) :=
    ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ)).comp σ).comp f
  have h1 : ρ w = 1 := by
    refine Subtype.ext (Matrix.ext fun i j => sub_eq_zero.1 ?_)
    have h0 := eval_eq_zero_of_forall_twisted_handlebody
      (universalMatrix _ w i j - algebraMap ℂ _ ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j))
      (fun X L hL ρ₁ hρ₁ => ?_) ρ
    · simpa [evalRepresentation_universalMatrix] using h0
    obtain ⟨φ, hb, he, hx, hs⟩ := exists_diffeomorph_seq hL
    let T : FundamentalGroup (Surface g) (base g) →* SL(2, ℂ) :=
      (FreeGroup.lift fun k : Fin g => X k).comp W
    have hT : ∀ k < g, T ((loops g).x k) = X k ∧ T ((loops g).s k) = 1 := fun k hk =>
      ⟨by simp [T, (hW ⟨k, hk⟩).1], by simp [T, (hW ⟨k, hk⟩).2]⟩
    have hρ : (T.comp (loopAction φ hb)).comp (presentation g) = ρ₁ :=
      PresentedGroup.ext fun x => by
        rw [hρ₁]
        exact map_loopAction_presentation_of T hT hL hx hs x
    have h2 : ρ₁ w = 1 := by
      rw [← hρ]
      show FreeGroup.lift _ (W (loopAction φ hb (presentation g w))) = 1
      rw [hall φ hb (isOrientationPreserving_of_eventuallyEq_id _ φ he) he, map_one]
    simp [evalRepresentation_universalMatrix, h2]
  refine hf (hσ ?_)
  rw [map_one]
  ext a b
  have := congrArg (fun M : SL(2, ℂ) => M.1 a b) h1
  fin_cases a <;> fin_cases b <;> simpa [ρ] using this

end Canon.StandardSurface

end
