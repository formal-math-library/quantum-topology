/-
Lifting loops of a mapping torus to the universal cover of the fibre times the line.
-/
import Canon.Lemmas.Covering.ProdMap
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.Topology.MappingTorus.Quotient
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting

/-!
# Loops of a mapping torus in the universal cover

Let `π : E → S` be a universal covering and `f` a homeomorphism of `S`.  The composite of
`E × ℝ → S × ℝ` and the projection onto the mapping torus is a universal covering: paths lift,
homotopic paths have lifts with the same end, and paths whose lifts have the same ends are
homotopic.  The lift of a loop ends at the image of its start under `(x, t) ↦ (Φ x, t + m)`, where
`Φ` is a lift of `f ^ m`.

## Main results

* `MappingTorusB.exists_monodromy`: the homomorphism `h ↦ (m, Φ)` on an abelian group of loops.
-/

open Set Function Topology
open scoped unitInterval

noncomputable section

namespace MappingTorusB

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {π : E → S} (f : S ≃ₜ S)

/-- The projection of the universal cover of the fibre times the line onto the mapping torus. -/
def coverProj (π : E → S) (a : E × ℝ) : MappingTorusB f := mk f (π a.1, a.2)

/-- The projection from the universal cover is continuous. -/
theorem continuous_coverProj (hπ : Continuous π) : Continuous (coverProj f π) :=
  (isPresentation_mk f).continuous.comp
    ((hπ.comp continuous_fst).prodMk continuous_snd)

/-- Paths of the mapping torus lift to the universal cover. -/
theorem exists_path_lift_coverProj (hπ : IsCoveringMap π) {y z : MappingTorusB f} (η : Path y z)
    {a : E × ℝ} (ha : coverProj f π a = y) :
    ∃ (b : E × ℝ) (Γ : Path a b), ∀ t, coverProj f π (Γ t) = η t := by
  have hq := (isPresentation_mk f).isCoveringMap
  have hp := hπ.prodMap (IsCoveringMap.id (X := ℝ))
  let η' := hq.liftPath η.toContinuousMap (π a.1, a.2) (η.source.trans ha.symm)
  have h0 : η' 0 = Prod.map π id a := hq.liftPath_zero ..
  exact ⟨_, ⟨hp.liftPath η' a h0, hp.liftPath_zero .., rfl⟩, fun t =>
    (congrArg (mk f) (congrFun (hp.liftPath_lifts η' a h0) t)).trans
      (congrFun (hq.liftPath_lifts η.toContinuousMap _ _) t)⟩

/-- Lifts of homotopic paths from one point end at one point. -/
theorem target_eq_of_coverProj (hπ : IsCoveringMap π) {y z : MappingTorusB f} {η η' : Path y z}
    (h : η.Homotopic η') {a b c : E × ℝ} (Γ : Path a b) (Γ' : Path a c)
    (hΓ : ∀ t, coverProj f π (Γ t) = η t) (hΓ' : ∀ t, coverProj f π (Γ' t) = η' t) : b = c := by
  have hq := (isPresentation_mk f).isCoveringMap
  have hp := hπ.prodMap (IsCoveringMap.id (X := ℝ))
  have h1 : η.toContinuousMap.HomotopicRel η'.toContinuousMap {0, 1} := h
  have h2 : ((⟨_, hp.continuous⟩ : C(E × ℝ, S × ℝ)).comp Γ.toContinuousMap).HomotopicRel
      ((⟨_, hp.continuous⟩ : C(E × ℝ, S × ℝ)).comp Γ'.toContinuousMap) {0, 1} :=
    (hq.homotopicRel_iff_comp ⟨0, .inl rfl,
      congrArg (Prod.map π id) (Γ.source.trans Γ'.source.symm)⟩).2 (by
        convert h1 using 1
        · exact ContinuousMap.ext hΓ
        · exact ContinuousMap.ext hΓ')
  obtain ⟨F⟩ := (hp.homotopicRel_iff_comp ⟨0, .inl rfl, Γ.source.trans Γ'.source.symm⟩).2 h2
  exact Γ.target.symm.trans ((F.eq_fst 0 (.inr rfl)).symm.trans
    ((F.eq_snd 0 (.inr rfl)).trans Γ'.target))

/-- Paths whose lifts have the same ends are homotopic. -/
theorem homotopic_of_coverProj [SimplyConnectedSpace E] (hπ : Continuous π)
    {y z : MappingTorusB f} {η η' : Path y z} {a b c d : E × ℝ} (Γ : Path a b) (Γ' : Path c d)
    (hac : a = c) (hbd : b = d) (hΓ : ∀ t, coverProj f π (Γ t) = η t)
    (hΓ' : ∀ t, coverProj f π (Γ' t) = η' t) : η.Homotopic η' := by
  subst hac hbd
  have : SimplyConnectedSpace (E × ℝ) := SimplyConnectedSpace.prod
  have hy : coverProj f π a = y := by rw [← Γ.source, hΓ, η.source]
  have hz : coverProj f π b = z := by rw [← Γ.target, hΓ, η.target]
  subst hy hz
  obtain rfl : η = Γ.map (continuous_coverProj f hπ) := Path.ext (funext fun t => (hΓ t).symm)
  obtain rfl : η' = Γ'.map (continuous_coverProj f hπ) :=
    Path.ext (funext fun t => (hΓ' t).symm)
  exact (SimplyConnectedSpace.paths_homotopic Γ Γ').map ⟨_, continuous_coverProj f hπ⟩

variable {f}

/-- Lifts of one power of `f` that agree at one point are equal. -/
theorem lift_zpow_ext [PreconnectedSpace E] (hπ : IsCoveringMap π) {m : ℤ} {Φ Φ' : E → E}
    (hΦ : Continuous Φ) (hΦ' : Continuous Φ') (h : ∀ x, π (Φ x) = (f ^ m) (π x))
    (h' : ∀ x, π (Φ' x) = (f ^ m) (π x)) {x : E} (hx : Φ x = Φ' x) : Φ = Φ' :=
  hπ.eq_of_comp_eq hΦ hΦ' (funext fun y => (h y).trans (h' y).symm) x hx

/-- Every power of `f` has a lift through given points. -/
theorem exists_lift_zpow [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    (hπ : IsCoveringMap π) (m : ℤ) {x x' : E} (hx : π x' = (f ^ m) (π x)) :
    ∃ Φ : E ≃ₜ E, (∀ y, π (Φ y) = (f ^ m) (π y)) ∧ Φ x = x' := by
  obtain ⟨L, ⟨hL0, hL⟩, -⟩ := hπ.existsUnique_continuousMap_lifts
    ⟨fun y => (f ^ m) (π y), (f ^ m).continuous.comp hπ.continuous⟩ x x' hx
  obtain ⟨L', ⟨hL'0, hL'⟩, -⟩ := hπ.existsUnique_continuousMap_lifts
    ⟨fun y => (f ^ (-m)) (π y), (f ^ (-m)).continuous.comp hπ.continuous⟩ x' x (by
      show π x = (f ^ (-m)) (π x')
      rw [hx, ← Homeomorph.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
        Homeomorph.one_apply])
  have hl : ∀ y, π (L y) = (f ^ m) (π y) := congrFun hL
  have hl' : ∀ y, π (L' y) = (f ^ (-m)) (π y) := congrFun hL'
  have h1 : L' ∘ L = id := hπ.eq_of_comp_eq (L'.continuous.comp L.continuous) continuous_id
    (funext fun y => by
      simp only [comp_apply, id_eq]
      rw [hl', hl, ← Homeomorph.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
        Homeomorph.one_apply])
    x (by simp [hL0, hL'0])
  have h2 : L ∘ L' = id := hπ.eq_of_comp_eq (L.continuous.comp L'.continuous) continuous_id
    (funext fun y => by
      simp only [comp_apply, id_eq]
      rw [hl, hl', ← Homeomorph.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero,
        Homeomorph.one_apply])
    x' (by simp [hL0, hL'0])
  exact ⟨⟨⟨L, L', congrFun h1, congrFun h2⟩, L.continuous, L'.continuous⟩, hl, hL0⟩

omit [TopologicalSpace E] in
/-- The translation by a lift of a power of `f` covers the identity. -/
theorem coverProj_deck {m : ℤ} {Φ : E → E} (hΦ : ∀ x, π (Φ x) = (f ^ m) (π x)) (a : E × ℝ) :
    coverProj f π (Φ a.1, a.2 + m) = coverProj f π a := by
  refine (Eq.trans ?_ ((isPresentation_mk f).apply_shift m (π a.1, a.2)))
  rw [shift_apply, coverProj, hΦ]

/-- Two points with one image differ by a lift of a power of `f`. -/
theorem exists_deck_of_coverProj_eq [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    (hπ : IsCoveringMap π) {a b : E × ℝ} (h : coverProj f π b = coverProj f π a) :
    ∃ (m : ℤ) (Φ : E ≃ₜ E), (∀ y, π (Φ y) = (f ^ m) (π y)) ∧ Φ a.1 = b.1 ∧ b.2 = a.2 + m := by
  obtain ⟨m, hm⟩ := (isPresentation_mk f).apply_eq_iff.1 h.symm
  rw [shift_apply, Prod.mk.injEq] at hm
  obtain ⟨Φ, hΦ, hΦx⟩ := exists_lift_zpow hπ m hm.1
  exact ⟨m, Φ, hΦ, hΦx, hm.2⟩

/-- The lifts of powers of `f` along a commutative group of loops form a homomorphism: the lift of
a loop of `h` from `a` ends at `(Φ h a.1, a.2 + μ h)`. -/
theorem exists_monodromy [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    (hπ : IsCoveringMap π) {a : E × ℝ}
    (H : Subgroup (FundamentalGroup (MappingTorusB f) (coverProj f π a)))
    (hcomm : ∀ g h : H, g * h = h * g) :
    ∃ (μ : H →* Multiplicative ℤ) (Θ : H →* (E ≃ₜ E)),
      (∀ h x, π (Θ h x) = (f ^ Multiplicative.toAdd (μ h)) (π x)) ∧
      ∀ h : H, ∃ (η : Path (coverProj f π a) (coverProj f π a))
        (Γ : Path a (Θ h a.1, a.2 + Multiplicative.toAdd (μ h))),
        (h : FundamentalGroup _ _) = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk η) ∧
          ∀ t, coverProj f π (Γ t) = η t := by
  have key : ∀ h : H, ∃ (m : ℤ) (Φ : E ≃ₜ E) (η : Path (coverProj f π a) (coverProj f π a))
      (Γ : Path a (Φ a.1, a.2 + m)), (∀ y, π (Φ y) = (f ^ m) (π y)) ∧
      (h : FundamentalGroup _ _) = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk η) ∧
        ∀ t, coverProj f π (Γ t) = η t := by
    intro h
    obtain ⟨η, hη⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath h.1)
    obtain ⟨b, Γ, hΓ⟩ := exists_path_lift_coverProj f hπ η rfl
    have hb : coverProj f π b = coverProj f π a := by
      rw [← Γ.target, hΓ, η.target]
    obtain ⟨m, Φ, hΦ, hΦa, hm⟩ := exists_deck_of_coverProj_eq hπ hb
    exact ⟨m, Φ, η, Γ.cast rfl (Prod.ext hΦa hm.symm), hΦ,
      congrArg FundamentalGroup.fromPath hη.symm, hΓ⟩
  choose m Φ η Γ hΦ hη hΓ using key
  have hcont : ∀ h, Continuous fun b : E × ℝ => (Φ h b.1, b.2 + (m h : ℝ)) := fun h =>
    ((Φ h).continuous.comp continuous_fst).prodMk (continuous_snd.add continuous_const)
  have hmul : ∀ g h : H, m (g * h) = m g + m h ∧ ∀ x, Φ (g * h) x = Φ g (Φ h x) := by
    intro g h
    let Γ' : Path a (Φ g (Φ h a.1), a.2 + m h + m g) := (Γ g).trans ((Γ h).map (hcont g))
    have hhom : (η (g * h)).Homotopic ((η g).trans (η h)) := Path.Homotopic.Quotient.exact (by
      have hc : (g * h : H) = h * g := hcomm g h
      rw [Path.Homotopic.Quotient.mk_trans]
      have e1 := hη (g * h)
      have e2 : ((g * h : H) : FundamentalGroup _ (coverProj f π a)) = h.1 * g.1 := by
        rw [hc]; rfl
      rw [e2, hη g, hη h] at e1
      exact e1.symm)
    have hend := target_eq_of_coverProj f hπ hhom (Γ (g * h)) Γ' (hΓ _) (fun t => by
      simp only [Γ', Path.trans_apply]
      split_ifs
      · exact hΓ g _
      · exact (coverProj_deck (hΦ g) _).trans (hΓ h _))
    obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ hend
    have hm : m (g * h) = m g + m h := by exact_mod_cast (by linarith : (m (g * h) : ℝ) = m g + m h)
    refine ⟨hm, fun x => congrFun (lift_zpow_ext hπ (m := m g + m h) (Φ (g * h)).continuous
      ((Φ g).continuous.comp (Φ h).continuous) (fun y => by rw [hΦ, hm]) (fun y => by
        simp [hΦ, zpow_add]) h1) x⟩
  exact ⟨MonoidHom.mk' (fun h => Multiplicative.ofAdd (m h))
      (fun g h => congrArg Multiplicative.ofAdd (hmul g h).1),
    MonoidHom.mk' Φ (fun g h => Homeomorph.ext (hmul g h).2),
    fun h => hΦ h, fun h => ⟨η h, Γ h, hη h, hΓ h⟩⟩

end MappingTorusB

end
