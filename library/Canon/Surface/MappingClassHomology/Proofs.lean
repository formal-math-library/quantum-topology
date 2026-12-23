/-
Powell's theorem on the mapping class group of a closed surface: proof.
-/
import Canon.Surface.MappingClassHomology.Statements
import Canon.Surface.Wajnryb.Proofs.Perfect

/-!
# Proof of Powell's theorem

Perfectness is `Surface.ClosedOriented.commutator_mod_eq_top`, from the lantern relation and the
braid relations of Wajnryb's presentation; the abelianisation and the first homology follow.
-/

open scoped Manifold ContDiff TensorProduct

namespace Surface

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {g : ℕ}

/-- Proof of `Surface.mod_isPerfect`.

Route: the survey reads perfectness, a theorem of Powell, off Wajnryb's presentation. Of that
presentation only this is used: the twists generate
(`Canon.StandardSurface.closure_twists_stdCurve_eq_top`) and satisfy its relations
(`Canon.StandardSurface.TwistPairs.relations`). In a commutative quotient the braid relations make
the twists equal, and the lantern relation makes their common value trivial
(`Surface.Wajnryb.Relations.map_eq_one`); this gives
`Surface.ClosedOriented.commutator_homeoMod_eq_top`. Diffeomorphisms and homeomorphisms give one
group by `Surface.ClosedOriented.bijective_toHomeoMod`, and the first homology is the
abelianisation (`groupHomology.H1AddEquivOfIsTrivial`). -/
theorem mod_isPerfect_proved (Sg : ClosedOriented S g) (hg : 3 ≤ g) :
    Nonempty (Mod Sg.orientation (∅ : Set S) ≃* HomeoMod Sg.orientation (∅ : Set S)) ∧
    commutator (Mod Sg.orientation (∅ : Set S)) = ⊤ ∧
    Subsingleton (Abelianization (Mod Sg.orientation (∅ : Set S))) ∧
    Subsingleton (groupHomology (Rep.trivial ℤ (Mod Sg.orientation (∅ : Set S)) ℤ) 1) := by
  have hc := Sg.commutator_mod_eq_top hg
  have hab : Subsingleton (Abelianization (Mod Sg.orientation (∅ : Set S))) := by
    refine subsingleton_of_forall_eq 1 fun a => ?_
    obtain ⟨m, rfl⟩ := QuotientGroup.mk_surjective a
    exact (QuotientGroup.eq_one_iff m).2 (hc ▸ Subgroup.mem_top m)
  refine ⟨⟨MulEquiv.ofBijective _ (Sg.bijective_toHomeoMod (by omega))⟩, hc, hab, ?_⟩
  have : Subsingleton (Additive (Abelianization (Mod Sg.orientation (∅ : Set S)))) := hab
  have : Subsingleton
      (Additive (Abelianization (Mod Sg.orientation (∅ : Set S))) ⊗[ℤ] ℤ) :=
    (TensorProduct.rid ℤ _).injective.subsingleton
  exact (groupHomology.H1AddEquivOfIsTrivial
    (Rep.trivial ℤ (Mod Sg.orientation (∅ : Set S)) ℤ)).injective.subsingleton

end Surface
