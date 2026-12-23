import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Published2.Covering.DeckClass
import Canon.Topology.Covering.Deck.Sanity

/-!
# Tests for the deck transformations of a free homotopy class
-/

noncomputable section

namespace Published2.Covering.DeckClassSanity

open Goldman Real

open scoped unitInterval

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

/-- Property: the deck transformations of a class are closed under conjugation, because a deck
transformation carries one lift of a curve to another one. -/
theorem conj_mem {c : FreeLoopClass X} {D : deckTransformations p} (hD : D ∈ deckClass p c)
    (g : deckTransformations p) : g * D * g⁻¹ ∈ deckClass p c := by
  obtain ⟨γ, δ, hγ, hp, ht⟩ := hD
  have hg : ∀ e, p ((g : E ≃ₜ E) e) = p e := fun e => congrFun g.2 e
  refine ⟨γ, ⟨fun t => (g : E ≃ₜ E) (δ t), by fun_prop⟩, hγ, fun t => (hg _).trans (hp t),
    fun t => ?_⟩
  have h : ((g⁻¹ : deckTransformations p) : E ≃ₜ E) ((g : E ≃ₜ E) (δ t)) = δ t :=
    (g : E ≃ₜ E).symm_apply_apply (δ t)
  change (g : E ≃ₜ E) (δ (t + 1)) = (g : E ≃ₜ E) ((D : E ≃ₜ E)
    (((g⁻¹ : deckTransformations p) : E ≃ₜ E) ((g : E ≃ₜ E) (δ t))))
  rw [h, ht]

/-- Two lifts of one path to a connected space that agree somewhere are equal. -/
private theorem lift_unique (cov : IsCoveringMap p) {f g : C(ℝ, E)} (h : ∀ t, p (f t) = p (g t))
    {a : ℝ} (ha : f a = g a) (t : ℝ) : f t = g t :=
  congrFun (cov.eq_of_comp_eq f.continuous g.continuous (funext h) a ha) t

/-- Property: for a normal covering with connected total space any two deck transformations that
belong to one free homotopy class of closed curves are conjugate. -/
theorem isConj_of_mem [ConnectedSpace E] (hn : IsNormalCovering p) {c : FreeLoopClass X}
    {D₁ D₂ : deckTransformations p} (h₁ : D₁ ∈ deckClass p c) (h₂ : D₂ ∈ deckClass p c) :
    IsConj D₁ D₂ := by
  obtain ⟨γ₁, δ₁, hγ₁, hp₁, ht₁⟩ := h₁
  obtain ⟨γ₂, δ₂, hγ₂, hp₂, ht₂⟩ := h₂
  have cov := hn.isCoveringMap
  have hdeck : ∀ (g : deckTransformations p) (e : E), p ((g : E ≃ₜ E) e) = p e :=
    fun g e => congrFun g.2 e
  obtain ⟨F⟩ : γ₁.Homotopic γ₂ := Quotient.exact (hγ₁.trans hγ₂.symm)
  have hexp : ∀ t : ℝ, Circle.exp (2 * π * (t + 1)) = Circle.exp (2 * π * t) := fun t => by
    rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]
  -- the homotopy of the unrolled curves and its lift
  let H : C(I × ℝ, X) := ⟨fun x => F (x.1, Circle.exp (2 * π * x.2)), by fun_prop⟩
  have H0 : ∀ t, H (0, t) = p (δ₁ t) := fun t => by
    rw [hp₁]
    exact F.map_zero_left _
  let L := cov.liftHomotopy H δ₁ H0
  have hL : ∀ x, p (L x) = H x := congrFun (cov.liftHomotopy_lifts H δ₁ H0)
  have hL0 : ∀ t, L (0, t) = δ₁ t := cov.liftHomotopy_zero H δ₁ H0
  have hLt : ∀ (s : I) (t : ℝ), L (s, t + 1) = (D₁ : E ≃ₜ E) (L (s, t)) := by
    intro s t
    refine congrFun (cov.eq_of_comp_eq (g₁ := fun s : I => L (s, t + 1))
      (g₂ := fun s : I => (D₁ : E ≃ₜ E) (L (s, t))) (by fun_prop) (by fun_prop)
      (funext fun s => ?_) 0 ?_) s
    · change p (L (s, t + 1)) = p ((D₁ : E ≃ₜ E) (L (s, t)))
      rw [hdeck, hL, hL]
      change F (s, Circle.exp (2 * π * (t + 1))) = F (s, Circle.exp (2 * π * t))
      rw [hexp]
    · rw [hL0, hL0, ht₁]
  -- at the end of the homotopy there are two lifts of the second curve
  have hfib : ∀ t, p (L (1, t)) = p (δ₂ t) := fun t => by
    rw [hL, hp₂]
    exact F.map_one_left _
  obtain ⟨g, hg, hg0⟩ := hn.exists_deck _ _ (hfib 0)
  have hgL : ∀ t, g (L (1, t)) = δ₂ t := fun t =>
    lift_unique cov (f := ⟨fun t => g (L (1, t)), by fun_prop⟩) (g := δ₂)
      (fun t => (congrFun hg _).trans (hfib t)) hg0 t
  refine isConj_iff.2 ⟨⟨g, hg⟩, Subtype.ext
    (DeckTransformationsSanity.eq_of_apply_eq cov (Subtype.prop _) D₂.2 (δ₂ 0) ?_)⟩
  change g ((D₁ : E ≃ₜ E) (g.symm (δ₂ 0))) = (D₂ : E ≃ₜ E) (δ₂ 0)
  rw [← hgL 0, g.symm_apply_apply, ← hLt, hgL, hgL, ht₂]

/-- Property: for a normal covering with connected total space the class of a closed curve that
passes below a point of the total space has a deck transformation. -/
theorem nonempty_of_mem_range [ConnectedSpace E] (hn : IsNormalCovering p) (γ : C(Circle, X))
    (e : E) (he : p e = γ 1) : (deckClass p (FreeLoopClass.mk γ)).Nonempty := by
  have cov := hn.isCoveringMap
  obtain ⟨δ, ⟨h0, hδ⟩, -⟩ := cov.existsUnique_continuousMap_lifts
    (A := ℝ) ⟨fun t : ℝ => γ (Circle.exp (2 * π * t)), by fun_prop⟩ 0 e (by simpa using he)
  have hδ' : ∀ t, p (δ t) = γ (Circle.exp (2 * π * t)) := congrFun hδ
  have hper : ∀ t, p (δ t) = p (δ (t + 1)) := fun t => by
    rw [hδ', hδ', mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]
  obtain ⟨g, hg, hg0⟩ := hn.exists_deck _ _ (hper 0)
  exact ⟨⟨g, hg⟩, γ, δ, rfl, hδ', fun t => (lift_unique cov (f := ⟨fun t => g (δ t), by fun_prop⟩)
    (g := ⟨fun t => δ (t + 1), by fun_prop⟩) (fun t => (congrFun hg _).trans (hper t)) hg0 t).symm⟩

/-- Property: for a normal covering with connected total space the deck transformations of a free
homotopy class are one conjugacy class of the deck group. -/
theorem exists_eq_carrier [ConnectedSpace E] (hn : IsNormalCovering p)
    (hs : Function.Surjective p) (c : FreeLoopClass X) :
    ∃ C : ConjClasses (deckTransformations p), deckClass p c = C.carrier := by
  induction c using Quotient.inductionOn with
  | h γ =>
    obtain ⟨e, he⟩ := hs (γ 1)
    obtain ⟨D, hD⟩ := nonempty_of_mem_range hn γ e he
    refine ⟨ConjClasses.mk D, Set.ext fun D' => ⟨fun h => ?_, fun h => ?_⟩⟩
    · exact ConjClasses.mem_carrier_iff_mk_eq.2 (ConjClasses.mk_eq_mk_iff_isConj.2
        (isConj_of_mem hn h hD))
    · obtain ⟨g, rfl⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1
        (ConjClasses.mem_carrier_iff_mk_eq.1 h)).symm
      exact conj_mem hD g

/-- Example: for the helix covering of the circle the curve that runs `n` times around the circle
belongs to the translation by `2πn` alone. -/
theorem mem_deckClass_exp_iff (n : ℤ) (D : deckTransformations (Circle.exp : ℝ → Circle)) :
    D ∈ deckClass Circle.exp (FreeLoopClass.mk ⟨fun z => z ^ n, by fun_prop⟩) ↔
      (D : ℝ ≃ₜ ℝ) 0 = n * (2 * π) := by
  let T : deckTransformations (Circle.exp : ℝ → Circle) := ⟨Homeomorph.addRight (n * (2 * π)),
    DeckTransformationsSanity.addRight_mem_deckTransformations_exp n⟩
  have hT : T ∈ deckClass Circle.exp (FreeLoopClass.mk ⟨fun z => z ^ n, by fun_prop⟩) := by
    refine ⟨_, ⟨fun t => n * (2 * π * t), by fun_prop⟩, rfl, fun t => ?_, fun t => ?_⟩
    · change Circle.exp (n * (2 * π * t)) = Circle.exp (2 * π * t) ^ n
      rw [← Circle.exp_zsmul, zsmul_eq_mul]
    · change n * (2 * π * (t + 1)) = n * (2 * π * t) + n * (2 * π)
      ring
  have hT0 : (T : ℝ ≃ₜ ℝ) 0 = n * (2 * π) := zero_add _
  refine ⟨fun hD => ?_, fun hD => ?_⟩
  · obtain ⟨g, rfl⟩ := isConj_iff.1
      (isConj_of_mem DeckTransformationsSanity.isNormalCovering_exp hT hD)
    obtain ⟨e⟩ := DeckTransformationsSanity.nonempty_int_mulEquiv_deckTransformations_exp
    have : g * T * g⁻¹ = T := e.symm.injective (by simp)
    rw [this, hT0]
  · have : D = T := Subtype.ext (DeckTransformationsSanity.eq_of_apply_eq Circle.isCoveringMap_exp
      D.2 T.2 0 (hD.trans hT0.symm))
    rwa [this]

/-- Example: a constant curve belongs to the identity. -/
theorem one_mem_const (e : E) : 1 ∈ deckClass p (FreeLoopClass.mk (.const Circle (p e))) :=
  ⟨_, .const ℝ e, rfl, fun _ => rfl, fun _ => rfl⟩

private theorem homotopic_cast {x y y' : X} (h : y' = y) {a b : Path x y} (hab : a.Homotopic b) :
    (a.cast rfl h).Homotopic (b.cast rfl h) := by
  subst h
  exact hab

/-- Property: let the total space be simply connected.  A path from a point `e` to its image under
a deck transformation that belongs to the class of `γ` projects to a loop, and the element of the
fundamental group that this loop gives is in the conjugacy class determined by `γ`. -/
theorem representsLoop_of_mem [SimplyConnectedSpace E] (hp : Continuous p) {γ : C(Circle, X)}
    {D : deckTransformations p} (hD : D ∈ deckClass p (FreeLoopClass.mk γ)) (e : E)
    (w : Path e ((D : E ≃ₜ E) e)) :
    FundamentalGroup.RepresentsLoop (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((w.map hp).cast rfl (congrFun D.2 e).symm))) γ := by
  obtain ⟨γ', δ, h, hδ, ht⟩ := hD
  rw [← FundamentalGroup.representsLoop_congr (Quotient.exact h)]
  let v : Path e (δ 0) := PathConnectedSpace.somePath _ _
  rw [← FundamentalGroup.representsLoop_mulEquivOfPath_iff (v.map hp)]
  let l : Path (δ 0) ((D : E ≃ₜ E) (δ 0)) :=
    ⟨⟨fun t : I => δ t, by fun_prop⟩, by simp, by simp [← ht]⟩
  have hD0 : p (δ 0) = p ((D : E ≃ₜ E) (δ 0)) := (congrFun D.2 (δ 0)).symm
  have key : (v.symm.trans (w.trans (v.map (D : E ≃ₜ E).continuous))).Homotopic l :=
    SimplyConnectedSpace.paths_homotopic _ _
  have hl : ∀ t : I, γ' (Circle.exp (2 * π * t)) = ((l.map hp).cast rfl hD0) t :=
    fun t => (hδ t).symm
  have := FundamentalGroup.representsLoop_fromPath _ γ' hl
  convert! this using 1
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_apply]
  refine (Quotient.sound ?_ : Path.Homotopic.Quotient.mk ((v.map hp).symm.trans
    (((w.map hp).cast rfl (congrFun D.2 e).symm).trans (v.map hp))) = _)
  convert! homotopic_cast hD0 (key.map ⟨p, hp⟩) using 1
  have hDv : ∀ x, p ((D : E ≃ₜ E) x) = p x := congrFun D.2
  ext t
  simp [Path.trans_apply, hDv]

end Published2.Covering.DeckClassSanity

end
