import Canon.Published2.MarkedSurface.IsotopyClass
import Canon.Published2.MarkedSurface.TransverseMulticurve.Sanity

/-!
# Tests for `Published2.TransverseMulticurve.IsotopyClass`

* `mk_eq_mk_iff`: two transverse multicurves have one class exactly when they are isotopic.
* `existsUnique_lift`: isotopy invariants are functions on the classes.
* `exists_ofLinkClass`: the class of a link determines the class of its multicurve.
* `mk_bent_eq_mk`, `mk_bent_ne_mk`: two arcs with a common end may be bent, but not past each other.
-/

namespace Published2.TransverseMulticurve.IsotopyClassSanity

open Skein TransverseMulticurveSanity SwappedEnds
open scoped Manifold ContDiff

section General

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {M : Set S}

/-- **One class means isotopic.** -/
theorem mk_eq_mk_iff {X Y : TransverseMulticurve I M} :
    IsotopyClass.mk X = IsotopyClass.mk Y ↔ X.IsIsotopic Y :=
  isIsotopic_equivalence.quot_mk_eq_iff X Y

/-- **Invariants.** A function on the transverse multicurves which takes equal values on isotopic
multicurves is a function of the class, in exactly one way. -/
theorem existsUnique_lift {A : Type*} (g : TransverseMulticurve I M → A)
    (hg : ∀ X Y, X.IsIsotopic Y → g X = g Y) :
    ∃! f : IsotopyClass I M → A, ∀ X, f (.mk X) = g X :=
  ⟨Quot.lift g hg, fun _ => rfl, fun _ hf => funext (Quot.ind hf)⟩

/-- **Links.** Forgetting the crossing data of a link gives a map from the classes of links to the
isotopy classes of transverse multicurves. -/
theorem exists_ofLinkClass : ∃ f : MulticurveLinkClass I M → IsotopyClass I M,
    ∀ L : MulticurveLink I M, f (.mk L) = .mk ⟨L.curves, L.transverse⟩ :=
  ⟨Quot.lift (fun L => Quot.mk _ (underlying L)) fun _ _ h => Quot.sound (isIsotopic_underlying h),
    fun _ => rfl⟩

end General

section Plane

attribute [local instance] Complex.finrank_real_complex_fact

/-- **Two arcs with a common end.** The class does not change when the two arcs are bent a
little. -/
theorem mk_bent_eq_mk (h₀ h₁) : IsotopyClass.mk ⟨{swapArc 0 true, swapArc 0 false}, h₀⟩ =
    .mk ⟨{swapArc (1 / 4) true, swapArc (1 / 4) false}, h₁⟩ :=
  Quot.sound isIsotopic_bentPair

/-- **Two arcs with a common end.** The class changes when the two arcs are bent past each other,
which makes them cross. -/
theorem mk_bent_ne_mk (h₀ h₁) : IsotopyClass.mk ⟨{swapArc 0 true, swapArc 0 false}, h₀⟩ ≠
    .mk ⟨{swapArc 1 true, swapArc 1 false}, h₁⟩ :=
  fun h => not_isIsotopic_bentPair (Or.inl (by norm_num)) (Or.inr rfl) (mk_eq_mk_iff.1 h)

end Plane

end Published2.TransverseMulticurve.IsotopyClassSanity
