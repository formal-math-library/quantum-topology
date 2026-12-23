/-
Tests for diagrams of links and their moves.
-/
import Canon.FloerAnalysis.Moves.Sanity
import Canon.Lemmas.Links5.AddPair
import Canon.Lemmas.Links5.Basepoints
import Canon.Lemmas.Links5.CrossedPairs
import Canon.Models.Published5.LinkDiagram.MirrorGrid
import Canon.Published5.LinkDiagram

/-!
# Tests for diagrams of links and their moves

* Diagrams: every component of the surface off one family of circles holds one basepoint of the
  second kind; the components of the link are read off the diagram.
* Moves: for knots they are the moves of pointed diagrams that respect the second basepoints; every
  move may be undone, and it keeps the number of pairs on every component of the link.
* Free stabilisations: every diagram has one next to every second basepoint; it adds one pair to
  the component of that basepoint, which the link passes just before it, and two circles that meet
  in two points and meet no other circle.  A diagram and its mirror image, whose circles and
  basepoints correspond, may have different free stabilisations.
* Steps and chains: they never lose pairs of basepoints, so no chain undoes a free stabilisation;
  chains reach every number of further pairs on the components; diagrams that lead to each other are
  connected by moves.
* Examples: the unlink with one pair on each component, and the unknot with two pairs.
* Non-example: the unlink with a further pair on one component or on the other one.
-/

namespace Published5

open Set Metric FloerAnalysis FloerAnalysis.SphereSymmetries

open scoped Manifold ContDiff

namespace LinkDiagram

variable {l : ℕ} {P P' Q R : LinkDiagram l}

section Diagram

/-- The second basepoints of different pairs are different. -/
theorem z_injective (P : LinkDiagram l) : Function.Injective P.z := fun i j h =>
  lower_unique (P.lower_pair i) (h ▸ P.lower_pair j)

/-- Every component of the surface without the lower circles holds exactly one second
basepoint. -/
theorem existsUnique_z_lower (P : LinkDiagram l) {p : P.Surface} (hp : p ∉ ⋃ i, range (P.lower i)) :
    ∃! i, P.z i ∈ connectedComponentIn (⋃ i, range (P.lower i))ᶜ p := by
  obtain ⟨m, hm, -⟩ := P.lower_component p hp
  refine ⟨m, connectedComponentIn_eq hm ▸ P.lower_pair m, fun i hi => ?_⟩
  exact lower_unique (P.lower_pair i) (by rwa [← connectedComponentIn_eq hm])

/-- Every component of the surface without the upper circles holds exactly one second
basepoint. -/
theorem existsUnique_z_upper (P : LinkDiagram l) {p : P.Surface} (hp : p ∉ ⋃ j, range (P.upper j)) :
    ∃! i, P.z i ∈ connectedComponentIn (⋃ j, range (P.upper j))ᶜ p := by
  obtain ⟨ν, hν, -⟩ := P.upper_pair
  obtain ⟨m, hm, -⟩ := P.upper_component p hp
  refine ⟨ν m, connectedComponentIn_eq hm ▸ hν m, fun i hi => ?_⟩
  have h1 := hν (ν.symm i)
  rw [ν.apply_symm_apply] at h1
  exact ν.symm_apply_eq.1 (upper_unique h1 (by rwa [← connectedComponentIn_eq hm]))

/-- The components of the link are read off the diagram: two pairs lie on one component exactly
when the permutation given by the components off the upper circles has them in one cycle. -/
theorem component_eq_iff (P : LinkDiagram l) {ν : Equiv.Perm (Fin P.k)}
    (hν : ∀ i, P.z (ν i) ∈ connectedComponentIn (⋃ j, range (P.upper j))ᶜ (P.w i))
    (i j : Fin P.k) : P.component i = P.component j ↔ ν.SameCycle i j := by
  obtain ⟨ν', hν', h⟩ := P.upper_pair
  have : ν = ν' := Equiv.ext fun i =>
    (P.existsUnique_z_upper fun h => P.w_notMem i (Or.inr h)).unique (hν i) (hν' i)
  rw [this, h]

/-- A link has at most as many components as its diagram has pairs of basepoints. -/
theorem le_k (P : LinkDiagram l) : l ≤ P.k := by
  simpa using Fintype.card_le_of_surjective _ P.component_surjective

end Diagram

section Moves

/-- An injective map that carries the basepoints keeps the number of pairs on every component. -/
theorem CarriesBasepoints.ncard_eq {f : P.Surface → Q.Surface} {new : Set (Fin Q.k)}
    (h : CarriesBasepoints P Q f new) (hf : InjOn f (range P.w)) (c : Fin l) :
    {j | P.component j = c}.ncard = {j | Q.component j = c ∧ j ∉ new}.ncard := by
  rw [← ncard_image_of_injective _ Q.w_injective, ← (h c).1,
    (hf.mono (image_subset_range _ _)).ncard_image,
    ncard_image_of_injective _ P.w_injective]

/-- A map that carries the basepoints component by component carries the set of all first
basepoints to that of the other diagram, and likewise the second ones. -/
theorem CarriesBasepoints.image_range {f : P.Surface → Q.Surface}
    (h : CarriesBasepoints P Q f ∅) : f '' range P.w = range Q.w ∧ f '' range P.z = range Q.z := by
  simp only [CarriesBasepoints, mem_empty_iff_false, not_false_eq_true, and_true] at h
  constructor
  · rw [range_eq_iUnion P.w P.component, range_eq_iUnion Q.w Q.component, image_iUnion]
    exact iUnion_congr fun c => (h c).1
  · rw [range_eq_iUnion P.z P.component, range_eq_iUnion Q.z Q.component, image_iUnion]
    exact iUnion_congr fun c => (h c).2

/-- For a knot it is enough to carry each of the two sets of basepoints to the other diagram. -/
theorem carriesBasepoints_of_knot {P Q : LinkDiagram 1} {f : P.Surface → Q.Surface}
    (hw : f '' range P.w = range Q.w) (hz : f '' range P.z = range Q.z) :
    CarriesBasepoints P Q f ∅ := fun c => by
  simp only [Subsingleton.elim _ c, mem_empty_iff_false, not_false_eq_true, and_self, ofPred_true,
    image_univ]
  exact ⟨hw, hz⟩

/-- A map that carries the pairs of basepoints one by one, to pairs on the components of the same
numbers, carries the basepoints. -/
theorem carriesBasepoints_of_equiv {f : P.Surface → Q.Surface} (σ : Fin P.k ≃ Fin Q.k)
    (hσ : ∀ i, Q.component (σ i) = P.component i) (hw : ∀ i, f (P.w i) = Q.w (σ i))
    (hz : ∀ i, f (P.z i) = Q.z (σ i)) : CarriesBasepoints P Q f ∅ := fun c => by
  have h : {j | Q.component j = c ∧ j ∉ (∅ : Set (Fin Q.k))} = σ '' {i | P.component i = c} := by
    ext j
    simp [σ.image_eq_preimage_symm, ← hσ]
  simp only [h, image_image, hw, hz, and_self]

/-- The inverse of an identification of the basepoints is one. -/
theorem CarriesBasepoints.symm {e : P.Surface ≃ Q.Surface} (h : CarriesBasepoints P Q e ∅) :
    CarriesBasepoints Q P e.symm ∅ := fun c => by
  have := h c
  simp only [mem_empty_iff_false, not_false_eq_true, and_true] at this ⊢
  rw [← this.1, ← this.2, e.symm_image_image, e.symm_image_image]
  exact ⟨rfl, rfl⟩

/-- Agreement. A move of diagrams of links is a move of the pointed diagrams that respects the set
of second basepoints. -/
theorem IsMove.isMove (h : IsMove P Q) : PointedDiagram.IsMove P.toPointedDiagram (range P.z)
    Q.toPointedDiagram (range Q.z) := by
  have stab : ∀ {P Q : LinkDiagram l}, IsStabilisation P Q → PointedDiagram.IsStabilisation
      P.toPointedDiagram (range P.z) Q.toPointedDiagram (range Q.z) := by
    rintro P Q ⟨p, a, b, c, f, hp, hc, hs, ht, h1, h2, ho, hl, hu, hb⟩
    exact ⟨p, a, b, c, f, by rwa [union_assoc], hc, hs, ht, h1, h2, ho, hl, hu, hb.image_range.1,
      hb.image_range.2⟩
  rcases h with ⟨e, he, h⟩ | ⟨e, he, h | h | h⟩ | h | h
  · exact Or.inl ⟨e, h, he.image_range.2⟩
  · exact Or.inr (Or.inl ⟨e, he.image_range.1, he.image_range.2, h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨e, he.image_range.1, he.image_range.2, Or.inl h⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨e, he.image_range.1, he.image_range.2, Or.inr h⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (stab h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (stab h))))

/-- Agreement. For diagrams of knots the moves are the moves of pointed diagrams that respect the
set of second basepoints. -/
theorem isMove_iff_of_knot {P Q : LinkDiagram 1} : IsMove P Q ↔ PointedDiagram.IsMove
    P.toPointedDiagram (range P.z) Q.toPointedDiagram (range Q.z) := by
  refine ⟨IsMove.isMove, fun h => ?_⟩
  have stab : ∀ {P Q : LinkDiagram 1}, PointedDiagram.IsStabilisation P.toPointedDiagram (range P.z)
      Q.toPointedDiagram (range Q.z) → IsStabilisation P Q := by
    rintro P Q ⟨p, a, b, c, f, hp, hc, hs, ht, h1, h2, ho, hl, hu, hw, hz⟩
    exact ⟨p, a, b, c, f, by rwa [union_assoc] at hp, hc, hs, ht, h1, h2, ho, hl, hu,
      carriesBasepoints_of_knot hw hz⟩
  rcases h with ⟨e, he, hz⟩ | ⟨e, hw, hz, h⟩ | ⟨e, hw, hz, h | h⟩ | h | h
  · exact Or.inl ⟨e, carriesBasepoints_of_knot he.2.2.2 hz, he⟩
  · exact Or.inr (Or.inl ⟨e, carriesBasepoints_of_knot hw hz, Or.inl h⟩)
  · exact Or.inr (Or.inl ⟨e, carriesBasepoints_of_knot hw hz, Or.inr (Or.inl h)⟩)
  · exact Or.inr (Or.inl ⟨e, carriesBasepoints_of_knot hw hz, Or.inr (Or.inr h)⟩)
  · exact Or.inr (Or.inr (Or.inl (stab h)))
  · exact Or.inr (Or.inr (Or.inr (stab h)))

/-- Every diagram is obtained from itself by a move, the identity. -/
theorem isMove_self (P : LinkDiagram l) : IsMove P P :=
  Or.inl ⟨Diffeomorph.refl _ _ _, fun c => by simp,
    PointedDiagram.isPointedDiffeomorphism_refl P.toPointedDiagram⟩

/-- Two identifications of families of circles that are inverse to each other. -/
theorem range_symm {S S' : Type} (e : S ≃ S') {d d' : ℕ} {δ : Fin d → Circle → S}
    {δ' : Fin d' → Circle → S'} (h : (range fun i => range (e ∘ δ i)) = range (range ∘ δ')) :
    (range fun i => range (e.symm ∘ δ' i)) = range (range ∘ δ) := by
  rw [show (range fun i => range (e.symm ∘ δ' i)) = image e.symm '' range (range ∘ δ') by
      rw [← range_comp]; exact congrArg range (funext fun i => range_comp e.symm (δ' i)),
    ← h, ← range_comp]
  exact congrArg range (funext fun i => by simp [← range_comp, Function.comp_def])

/-- An identification of diagrams carries all basepoints to all basepoints, and so does its
inverse. -/
theorem CarriesBasepoints.image_symm {e : P.Surface ≃ Q.Surface} (h : CarriesBasepoints P Q e ∅) :
    e.symm '' Q.basepoints = P.basepoints := by
  rw [basepoints, ← h.image_range.1, ← h.image_range.2, ← image_union, e.symm_image_image,
    basepoints]

/-- A move may be undone by a move. -/
theorem IsMove.symm (h : IsMove P Q) : IsMove Q P := by
  have isotopy : ∀ (e : P.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Q.Surface), CarriesBasepoints P Q e ∅ →
      ∀ (δ : Fin P.d → Circle → P.Surface) (δ' : Fin Q.d → Circle → Q.Surface),
        Pairwise (fun i j => Disjoint (range (δ' i)) (range (δ' j))) →
        IsSmoothCircleIsotopy Q.basepoints (fun i => e ∘ δ i) δ' →
          IsSmoothCircleIsotopy P.basepoints (fun i => e.symm ∘ δ' i) δ := by
    intro e he δ δ' hd h
    have hn := h.card_eq hd
    obtain ⟨ε, hε, hrev⟩ := h.exists_reverse
    have h1 := (isSmoothCircleIsotopy_congr hn.symm hε.symm rfl hrev).comp_diffeomorph
      (realDiffeo e.symm)
    rwa [show realDiffeo e.symm '' Q.basepoints = P.basepoints from
        CarriesBasepoints.image_symm (e := e.toEquiv) he,
      show (fun i => realDiffeo e.symm ∘ e ∘ δ i) = δ from
        funext fun i => funext fun u => e.symm_apply_apply (δ i u)] at h1
  have slide : ∀ (e : P.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Q.Surface), CarriesBasepoints P Q e ∅ →
      ∀ (δ : Fin P.d → Circle → P.Surface) (δ' : Fin Q.d → Circle → Q.Surface),
        IsSmoothHandleslide Q.basepoints (fun i => e ∘ δ i) δ' →
          IsSmoothHandleslide P.basepoints (fun i => e.symm ∘ δ' i) δ := by
    intro e he δ δ' h
    have h1 := h.symm.comp_diffeomorph (realDiffeo e.symm)
    rwa [show realDiffeo e.symm '' Q.basepoints = P.basepoints from
        CarriesBasepoints.image_symm (e := e.toEquiv) he,
      show (fun i => realDiffeo e.symm ∘ e ∘ δ i) = δ from
        funext fun i => funext fun u => e.symm_apply_apply (δ i u)] at h1
  rcases h with ⟨e, he, h⟩ | ⟨e, he, h⟩ | h | h
  · exact Or.inl ⟨e.symm, CarriesBasepoints.symm (e := e.toEquiv) he,
      PointedDiagram.IsPointedDiffeomorphism.symm _ _ h⟩
  · refine Or.inr (Or.inl ⟨e.symm, CarriesBasepoints.symm (e := e.toEquiv) he, ?_⟩)
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨isotopy e he _ _ Q.lower_disjoint h1, isotopy e he _ _ Q.upper_disjoint h2⟩
    · exact Or.inr (Or.inl ⟨range_symm e.toEquiv h1, slide e he _ _ h2⟩)
    · exact Or.inr (Or.inr ⟨range_symm e.toEquiv h1, slide e he _ _ h2⟩)
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inr (Or.inl h))

/-- A move keeps the number of pairs of basepoints on every component of the link. -/
theorem IsMove.pairs_eq (h : IsMove P Q) (c : Fin l) :
    {j | P.component j = c}.ncard = {j | Q.component j = c}.ncard := by
  have stab : ∀ {P Q : LinkDiagram l}, IsStabilisation P Q →
      {j | P.component j = c}.ncard = {j | Q.component j = c}.ncard := by
    rintro P Q ⟨p, a, b, _, f, hp, -, hs, -, -, -, -, -, -, hb⟩
    simpa using! hb.ncard_eq (f.injOn.mono fun x hx => hs ▸ fun h' =>
      hp (Or.inr (Or.inl (h' ▸ hx)))) c
  rcases h with ⟨e, he, -⟩ | ⟨e, he, -⟩ | h | h
  · simpa using! he.ncard_eq e.injective.injOn c
  · simpa using! he.ncard_eq e.injective.injOn c
  · exact stab h
  · exact (stab h).symm

end Moves

section FreeStabilisation

/-- No first basepoint is a second one. -/
theorem z_ne_w' (P : LinkDiagram l) (i j : Fin P.k) : P.z i ≠ P.w j := fun h => by
  have hj := P.lower_pair i
  rw [h] at hj
  have := lower_unique hj (mem_connectedComponentIn fun h' => P.w_notMem j (Or.inl h'))
  exact P.z_ne_w i (this ▸ h)

/-- There is room about every second basepoint off the circles and the other basepoints. -/
theorem exists_isClearDisc_z (P : LinkDiagram l) (i : Fin P.k) :
    ∃ ε, IsClearDisc (P.z i) (marking P.toPointedDiagram ∪ P.z '' {i}ᶜ) ε :=
  exists_isClearDisc_basepoint P.z_injective fun h =>
    h.elim (P.z_notMem i) fun ⟨j, hj⟩ => P.z_ne_w' i j hj.symm

/-- The diagram `P` with a new pair of basepoints and two new circles near the basepoint `z i`. -/
noncomputable def freeStabilised (P : LinkDiagram l) (i : Fin P.k) {ε : ℝ}
    (h : IsClearDisc (P.z i) (marking P.toPointedDiagram ∪ P.z '' {i}ᶜ) ε) : LinkDiagram l where
  toPointedDiagram := addPair (h.mono subset_union_left)
  z := addPoint P.z i ε
  component := P.component ∘ (Fin.cons i id : Fin (P.k + 1) → Fin P.k)
  z_ne_w := addPoint_ne_w h P.z_ne_w
  z_notMem := addPoint_notMem h P.z_notMem
  lower_pair := addPoint_mem_lower h P.lower_pair
  upper_pair := by
    obtain ⟨ν, hν, hc⟩ := P.upper_pair
    exact ⟨_, addPoint_mem_upper h hν, fun a b =>
      (hc _ _).trans (sameCycle_insert_iff ν i a b).symm⟩
  component_surjective := fun c => by
    obtain ⟨j, rfl⟩ := P.component_surjective c
    exact ⟨Fin.succ j, rfl⟩

/-- The images of the circles of a family with one more circle. -/
theorem range_range_cons {S : Type} {d : ℕ} (c : Circle → S) (γ : Fin d → Circle → S) :
    range (range ∘ (Fin.cons c γ : Fin (d + 1) → Circle → S)) =
      insert (range c) (range fun i => range (γ i)) := by
  rw [show range ∘ (Fin.cons c γ : Fin (d + 1) → Circle → S) = Fin.cons (range c) (range ∘ γ) from
    funext fun i => by induction i using Fin.cases <;> rfl, Fin.range_cons]
  rfl

/-- Example. The diagram with the new pair and the new circles is a free stabilisation. -/
theorem isFreeStabilisation_freeStabilised (P : LinkDiagram l) (i : Fin P.k) {ε : ℝ}
    (h : IsClearDisc (P.z i) (marking P.toPointedDiagram ∪ P.z '' {i}ᶜ) ε) :
    IsFreeStabilisation P (P.freeStabilised i h) i := by
  have ha := h.closedBall_subset (t := -3) (r := 2) (by norm_num [abs_le])
  have hb := h.closedBall_subset (t := 0) (r := 2) (by norm_num [abs_le])
  have hin : ∀ s t : ℝ, |s - t| < 2 → chartAt ℂ (P.z i) (P.z i) + (s * ε : ℝ) ∈
      ball (chartAt ℂ (P.z i) (P.z i) + (t * ε : ℝ)) (2 * ε) := fun s t hst => by
    rw [mem_ball, dist_add_mul _ h.1]
    exact mul_lt_mul_of_pos_right hst h.1
  have hout : ∀ s t : ℝ, 2 < |s - t| → chartAt ℂ (P.z i) (P.z i) + (s * ε : ℝ) ∉
      closedBall (chartAt ℂ (P.z i) (P.z i) + (t * ε : ℝ)) (2 * ε) := fun s t hst => by
    rw [mem_closedBall, dist_add_mul _ h.1, not_le]
    exact mul_lt_mul_of_pos_right hst h.1
  have carry : ∀ (x : Fin P.k → P.Surface) (x₀ : P.Surface) (c : Fin l),
      x '' {j | P.component j = c} = (Fin.cons x₀ x : Fin (P.k + 1) → P.Surface) ''
        {j | P.component ((Fin.cons i id : Fin (P.k + 1) → Fin P.k) j) = c ∧
          j ∉ ({0} : Set (Fin (P.k + 1)))} := by
    intro x x₀ c
    ext p
    simp only [mem_image, mem_ofPred_eq, mem_singleton_iff]
    rw [Fin.exists_fin_succ]
    simp [Fin.succ_ne_zero]
  refine ⟨Diffeomorph.refl _ _ _, (0 : Fin (P.k + 1)), chartAt ℂ (P.z i),
    chartAt ℂ (P.z i) (P.z i) + (-3 * ε : ℝ), chartAt ℂ (P.z i) (P.z i) + (0 * ε : ℝ), 2 * ε, 2 * ε,
    isOrientationPreservingOn_id univ, fun c => ?_, rfl, IsManifold.chart_mem_maximalAtlas _,
    (union_subset ha hb).trans h.2.1, h.encard_sphere_inter_sphere, ?_, ?_, ?_,
    ⟨_, ⟨hin (-3 / 2) (-3) (by norm_num [abs_lt]), hin (-3 / 2) 0 (by norm_num [abs_lt])⟩, rfl⟩,
    ⟨_, ⟨hin (-4) (-3) (by norm_num [abs_lt]), hout (-4) 0 (by norm_num [lt_abs])⟩, rfl⟩,
    ⟨_, ⟨hin 0 0 (by norm_num), hout 0 (-3) (by norm_num [lt_abs])⟩, nearPoint_zero (P.z i) ε⟩⟩
  · exact ⟨(image_id _).trans (carry P.w _ c), (image_id _).trans (carry P.z _ c)⟩
  · exact h.2.2.mono (image_mono (union_subset ha hb)) ((image_id _).subset.trans
      (subset_union_left.trans subset_union_left))
  · exact (range_range_cons _ P.lower).trans (congrArg (insert · _) (h.range_nearCircle _))
  · exact (range_range_cons _ P.upper).trans (congrArg (insert · _) (h.range_nearCircle _))

/-- Example. Every diagram has a free stabilisation next to every second basepoint. -/
theorem exists_isFreeStabilisation (P : LinkDiagram l) (i : Fin P.k) :
    ∃ Q, IsFreeStabilisation P Q i :=
  (P.exists_isClearDisc_z i).elim fun _ h => ⟨_, P.isFreeStabilisation_freeStabilised i h⟩

/-- A free stabilisation next to `z i` adds one pair of basepoints to the component of the pair `i`
and none to the other components. -/
theorem IsFreeStabilisation.pairs_eq {i : Fin P.k} (h : IsFreeStabilisation P Q i) (c : Fin l) :
    {j | Q.component j = c}.ncard =
      {j | P.component j = c}.ncard + if c = P.component i then 1 else 0 := by
  obtain ⟨e, n, _, _, _, _, _, -, he, hn, -⟩ := h
  rw [he.ncard_eq e.injective.injOn c]
  split_ifs with hc
  · have : {j | Q.component j = c} = insert n {j | Q.component j = c ∧ j ∉ ({n} : Set _)} := by
      ext j
      by_cases hj : j = n
      · simp [hj, hn, hc]
      · simp [hj]
    rw [this, ncard_insert_of_notMem (by simp)]
  · congr 1
    ext j
    refine ⟨fun hj => ⟨hj, ?_⟩, fun hj => hj.1⟩
    rintro rfl
    exact hc (hj.symm.trans hn)

/-- The number of all pairs of basepoints is the sum of the numbers on the components. -/
theorem sum_pairs (P : LinkDiagram l) : ∑ c, {j | P.component j = c}.ncard = P.k := by
  have := Finset.card_eq_sum_card_fiberwise (f := P.component) (s := Finset.univ)
    (t := Finset.univ) fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fin] at this
  refine Eq.trans (Finset.sum_congr rfl fun c _ => ?_) this.symm
  rw [← ncard_coe_finset]
  congr 1
  ext j
  simp

/-- A free stabilisation adds one pair of basepoints. -/
theorem IsFreeStabilisation.k_eq {i : Fin P.k} (h : IsFreeStabilisation P Q i) : Q.k = P.k + 1 := by
  rw [← Q.sum_pairs, ← P.sum_pairs, Finset.sum_congr rfl fun c _ => h.pairs_eq c,
    Finset.sum_add_distrib, Finset.sum_ite_eq' _ _, if_pos (Finset.mem_univ _)]

/-- If the circles of a family are the image of another family and one circle `δ j₀` more, then the
other circles lie in the image of that family. -/
theorem range_subset_image {S S' : Type} {d d' : ℕ} {δ : Fin d → Circle → S'}
    {δ' : Fin d' → Circle → S} {e : S → S'} {j₀ j : Fin d}
    (hδ : Pairwise fun i j => Disjoint (range (δ i)) (range (δ j)))
    (h : range (range ∘ δ) = insert (range (δ j₀)) (range fun i => range (e ∘ δ' i)))
    (hj : j ≠ j₀) : range (δ j) ⊆ e '' ⋃ i, range (δ' i) := by
  have h1 : range (δ j) ∈ insert (range (δ j₀)) (range fun i => range (e ∘ δ' i)) :=
    h ▸ mem_range_self j
  rcases h1 with h1 | ⟨q, h1 : range (e ∘ δ' q) = _⟩
  · exact absurd (mem_range_self (f := δ j) 1) (disjoint_right.1 (hδ hj) (h1 ▸ mem_range_self 1))
  · rw [← h1, range_comp]
    exact image_mono (subset_iUnion (fun i => range (δ' i)) q)

/-- If the circles of a family are the image of another family and one circle `δ j₀` more, then the
image of that family consists of all circles but `δ j₀`. -/
theorem range_eq_sdiff {S S' : Type} {d d' : ℕ} {δ : Fin d → Circle → S'} {δ' : Fin d' → Circle → S}
    {e : S → S'} {j₀ : Fin d} (h : range (range ∘ δ) =
      insert (range (δ j₀)) (range fun i => range (e ∘ δ' i)))
    (hd : Disjoint (range (δ j₀)) (e '' ⋃ i, range (δ' i))) :
    (range fun i => range (e ∘ δ' i)) = range (range ∘ δ) \ {range (δ j₀)} := by
  rw [h, insert_sdiff_of_mem _ (mem_singleton _), sdiff_singleton_eq_self]
  rintro ⟨i, hi : range (e ∘ δ' i) = _⟩
  have h1 := mem_range_self (f := δ j₀) 1
  refine disjoint_left.1 hd h1 ?_
  rw [← hi, range_comp] at h1
  exact image_mono (subset_iUnion (fun i => range (δ' i)) i) h1

/-- A free stabilisation next to `z i` keeps the diagram: an orientation-preserving diffeomorphism
carries the old circles to all circles but one lower and one upper circle, which meet in two points
and meet no other circle, and it carries the basepoints of the components other than that of `i`. -/
theorem IsFreeStabilisation.exists_diffeomorph {i : Fin P.k} (h : IsFreeStabilisation P Q i) :
    ∃ (e : P.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface) (a b : Fin Q.d),
      IsOrientationPreservingOn e univ ∧
      (∀ c, c ≠ P.component i →
        e '' (P.w '' {j | P.component j = c}) = Q.w '' {j | Q.component j = c}) ∧
      (range fun i => range (e ∘ P.lower i)) = range (range ∘ Q.lower) \ {range (Q.lower a)} ∧
      (range fun i => range (e ∘ P.upper i)) = range (range ∘ Q.upper) \ {range (Q.upper b)} ∧
      (range (Q.lower a) ∩ range (Q.upper b)).encard = 2 ∧
      (∀ j, j ≠ b → Disjoint (range (Q.lower a)) (range (Q.upper j))) ∧
      ∀ j, j ≠ a → Disjoint (range (Q.lower j)) (range (Q.upper b)) := by
  obtain ⟨e, n, c, a, b, r, s, ho, hc, hn, -, ht, hab, hd, hl, hu, -⟩ := h
  obtain ⟨i₀, hi₀ : range (Q.lower i₀) = _⟩ : c.symm '' sphere a r ∈ range (range ∘ Q.lower) :=
    hl ▸ mem_insert _ _
  obtain ⟨j₀, hj₀ : range (Q.upper j₀) = _⟩ : c.symm '' sphere b s ∈ range (range ∘ Q.upper) :=
    hu ▸ mem_insert _ _
  have hA : sphere a r ⊆ closedBall a r ∪ closedBall b s :=
    sphere_subset_closedBall.trans subset_union_left
  have hB : sphere b s ⊆ closedBall a r ∪ closedBall b s :=
    sphere_subset_closedBall.trans subset_union_right
  have hdA := hi₀ ▸ hd.mono_left (image_mono hA)
  have hdB := hj₀ ▸ hd.mono_left (image_mono hB)
  rw [← hi₀] at hl
  rw [← hj₀] at hu
  refine ⟨e, i₀, j₀, ho, fun c' hc' => (hc c').1.trans ?_,
    range_eq_sdiff hl (hdA.mono_right (image_mono subset_union_left)),
    range_eq_sdiff hu (hdB.mono_right (image_mono subset_union_right)), ?_, fun j hj => ?_,
    fun j hj => ?_⟩
  · congr 1
    ext j
    refine ⟨fun hj => hj.1, fun hj => ⟨hj, ?_⟩⟩
    rintro rfl
    exact hc' (hj.symm.trans hn)
  · rw [hi₀, hj₀, ← (c.symm.injOn.mono ht).image_inter hA hB, InjOn.encard_image, hab]
    exact (c.symm.injOn.mono ht).mono (inter_subset_left.trans hA)
  · exact hdA.mono_right
      ((range_subset_image Q.upper_disjoint hu hj).trans (image_mono subset_union_right))
  · exact (hdB.mono_right
      ((range_subset_image Q.lower_disjoint hl hj).trans (image_mono subset_union_left))).symm

/-- After a free stabilisation one lower and one upper circle meet in two points and meet no other
circle, as in the special form of a diagram that can be destabilised. -/
theorem IsFreeStabilisation.exists_circles {i : Fin P.k} (h : IsFreeStabilisation P Q i) :
    ∃ a b, (range (Q.lower a) ∩ range (Q.upper b)).encard = 2 ∧
      (∀ j, j ≠ b → Disjoint (range (Q.lower a)) (range (Q.upper j))) ∧
      ∀ j, j ≠ a → Disjoint (range (Q.lower j)) (range (Q.upper b)) :=
  let ⟨_, a, b, _, _, _, _, hab⟩ := h.exists_diffeomorph
  ⟨a, b, hab⟩

/-- In a free stabilisation next to `z i` the new basepoint `w n` shares its component off the upper
circles with `z i`: the link passes through the new pair just before `z i`. -/
theorem IsFreeStabilisation.exists_next {i : Fin P.k} (h : IsFreeStabilisation P Q i) :
    ∃ (e : P.Surface → Q.Surface) (n : Fin Q.k), CarriesBasepoints P Q e {n} ∧
      e (P.z i) ∈ connectedComponentIn (⋃ j, range (Q.upper j))ᶜ (Q.w n) := by
  obtain ⟨e, n, c, a, b, r, s, -, he, -, -, ht, -, hd, -, hu, hw, -, hz⟩ := h
  refine ⟨e, n, he, ?_⟩
  have hb : ball b s ⊆ closedBall a r ∪ closedBall b s :=
    ball_subset_closedBall.trans subset_union_right
  refine (((convex_ball b s).isPreconnected.image _
    (c.continuousOn_symm.mono (hb.trans ht))).subset_connectedComponentIn
      (image_mono inter_subset_right hw) ?_) (image_mono sdiff_subset hz)
  rintro _ ⟨ζ, hζ, rfl⟩ hm
  obtain ⟨j, hj⟩ := mem_iUnion.1 hm
  have hj' : range (Q.upper j) ∈ range (range ∘ Q.upper) := mem_range_self j
  rw [hu] at hj'
  rcases hj' with h1 | ⟨q, h1 : range (e ∘ P.upper q) = _⟩
  · rw [h1] at hj
    obtain ⟨ξ, hξ, hξζ⟩ := hj
    have := c.symm.injOn (ht (Or.inr (sphere_subset_closedBall hξ))) (ht (hb hζ)) hξζ
    exact (mem_ball.1 hζ).ne (this ▸ mem_sphere.1 hξ)
  · rw [← h1, range_comp] at hj
    exact disjoint_left.1 hd (mem_image_of_mem _ (hb hζ))
      (image_mono (fun x hx => Or.inr (mem_iUnion.2 ⟨q, hx⟩)) hj)

/-- A circle that misses all circles of the other family but one is not an old circle, if every old
circle meets at least two old circles of the other family. -/
theorem range_eq_of_disjoint {S S' : Type} {e : S ≃ S'} {d d' : ℕ} {δ ε : Fin d → Circle → S}
    {δ' ε' : Fin d' → Circle → S'} {a a' b b' : Fin d'} (hd : 1 < d)
    (hε : Pairwise fun i j => Disjoint (range (ε i)) (range (ε j)))
    (hδε : ∀ i j, ¬ Disjoint (range (δ i)) (range (ε j)))
    (h1 : (range fun i => range (e ∘ δ i)) = range (range ∘ δ') \ {range (δ' a)})
    (h2 : (range fun i => range (e ∘ ε i)) = range (range ∘ ε') \ {range (ε' b)})
    (h : ∀ j, j ≠ b' → Disjoint (range (δ' a')) (range (ε' j))) :
    range (δ' a') = range (δ' a) := by
  by_contra hne
  obtain ⟨i, hi : range (e ∘ δ i) = range (δ' a')⟩ := h1.ge ⟨mem_range_self a', hne⟩
  have key : ∀ j, range (ε' b') = e '' range (ε j) := fun j => by
    obtain ⟨⟨k, hk : range (ε' k) = range (e ∘ ε j)⟩, -⟩ := h2.le (mem_range_self j)
    by_cases hkb : k = b'
    · rw [← hkb, hk, range_comp]
    · have := h k hkb
      rw [← hi, hk, range_comp, range_comp, disjoint_image_iff e.injective] at this
      exact absurd this (hδε i j)
  have h3 : Disjoint (range (ε ⟨0, by omega⟩)) (range (ε ⟨1, hd⟩)) := hε (by simp)
  rw [← disjoint_image_iff e.injective, ← key, ← key] at h3
  exact disjoint_left.1 h3 (mem_range_self 1) (mem_range_self 1)

/-- The composition of two maps that preserve orientation preserves it. -/
theorem isOrientationPreservingOn_trans {S S' S'' : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [TopologicalSpace S'] [ChartedSpace ℂ S'] [TopologicalSpace S''] [ChartedSpace ℂ S'']
    {e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S'} {e' : S' ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S''}
    (h : IsOrientationPreservingOn e univ) (h' : IsOrientationPreservingOn e' univ) :
    IsOrientationPreservingOn (e.trans e') univ := fun x _ => by
  have h1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e' ∘ e) x =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e' (e x)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x) :=
    mfderiv_comp x ((e'.contMDiff _).mdifferentiableAt (by simp))
      ((e.contMDiff _).mdifferentiableAt (by simp))
  refine (mul_pos (h' (e x) trivial) (h x trivial)).trans_eq ?_
  exact (LinearMap.det_comp _ _).symm.trans (congrArg ContinuousLinearMap.det h1.symm)

/-- If two diagrams have a common free stabilisation and every lower circle of the first one meets
every upper circle, at least two of each kind, then an orientation-preserving diffeomorphism carries
the circles of the second diagram to those of the first one, and the basepoints on all components of
the link next to which no pair was added. -/
theorem IsFreeStabilisation.exists_diffeomorph_of_common {i : Fin P.k} {i' : Fin P'.k}
    (h : IsFreeStabilisation P Q i) (h' : IsFreeStabilisation P' Q i') (hd : 1 < P.d)
    (hP : ∀ a b, ¬ Disjoint (range (P.lower a)) (range (P.upper b))) :
    ∃ g : P'.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ P.Surface, IsOrientationPreservingOn g univ ∧
      (range fun a => range (g ∘ P'.lower a)) = range (range ∘ P.lower) ∧
      (range fun b => range (g ∘ P'.upper b)) = range (range ∘ P.upper) ∧
      ∀ c, c ≠ P.component i → c ≠ P'.component i' →
        g '' (P'.w '' {j | P'.component j = c}) = P.w '' {j | P.component j = c} := by
  obtain ⟨e, a, b, ho, hw, hl, hu, -⟩ := h.exists_diffeomorph
  obtain ⟨e', a', b', ho', hw', hl', hu', -, ha', hb'⟩ := h'.exists_diffeomorph
  have hA := range_eq_of_disjoint (e := e.toEquiv) hd P.upper_disjoint hP hl hu ha'
  have hB := range_eq_of_disjoint (e := e.toEquiv) hd P.lower_disjoint
    (fun i j hij => hP j i hij.symm) hu hl fun j hj => (hb' j hj).symm
  refine ⟨e'.trans e.symm,
    isOrientationPreservingOn_trans ho' (isOrientationPreservingOn_symm e ho),
    range_symm e.toEquiv (δ' := fun i => e' ∘ P'.lower i) (hl.trans (hA ▸ hl'.symm)),
    range_symm e.toEquiv (δ' := fun i => e' ∘ P'.upper i) (hu.trans (hB ▸ hu'.symm)),
    fun c hc hc' => ?_⟩
  have := congrArg (e.symm '' ·) ((hw' c hc').trans (hw c hc).symm)
  simp only [image_image, e.symm_apply_apply] at this ⊢
  exact this

end FreeStabilisation

section Steps

/-- A step never loses a pair of basepoints on a component of the link. -/
theorem IsStep.pairs_le (h : IsStep P Q) (c : Fin l) :
    {j | P.component j = c}.ncard ≤ {j | Q.component j = c}.ncard := by
  rcases h with h | ⟨i, h⟩
  · exact (h.pairs_eq c).le
  · exact (Nat.le_add_right _ _).trans_eq (h.pairs_eq c).symm

/-- Example. A step may keep the diagram. -/
theorem isStep_self (P : LinkDiagram l) : IsStep P P := .inl (isMove_self P)

/-- A step that can be undone by a step is a move. -/
theorem IsStep.isMove (h : IsStep P Q) (h' : IsStep Q P) : IsMove P Q :=
  h.resolve_right fun ⟨i, hi⟩ => by
    have := h'.pairs_le (P.component i)
    rw [hi.pairs_eq, if_pos rfl] at this
    omega

/-- Example. From every diagram a step leads to one with more basepoints. -/
theorem exists_isStep (P : LinkDiagram l) (i : Fin P.k) : ∃ Q, IsStep P Q ∧ P.k < Q.k :=
  (P.exists_isFreeStabilisation i).imp fun _ h => ⟨Or.inr ⟨i, h⟩, h.k_eq ▸ P.k.lt_succ_self⟩

/-- Chains of steps never lose a pair of basepoints on a component of the link. -/
theorem LeadsTo.pairs_le (h : LeadsTo P Q) (c : Fin l) :
    {j | P.component j = c}.ncard ≤ {j | Q.component j = c}.ncard := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => exact ih.trans (IsStep.pairs_le h c)

/-- Non-example. No chain of steps undoes a free stabilisation. -/
theorem IsFreeStabilisation.not_leadsTo {i : Fin P.k} (h : IsFreeStabilisation P Q i) :
    ¬ LeadsTo Q P := fun h' => by
  have := h'.pairs_le (P.component i)
  rw [h.pairs_eq, if_pos rfl] at this
  omega

/-- Two diagrams lead to each other exactly if a chain of Heegaard moves connects them. -/
theorem leadsTo_and_leadsTo_iff :
    LeadsTo P Q ∧ LeadsTo Q P ↔ Relation.ReflTransGen IsMove P Q := by
  have hmono {P Q : LinkDiagram l} : Relation.ReflTransGen IsMove P Q → LeadsTo P Q :=
    Relation.ReflTransGen.mono (fun _ _ => Or.inl) P Q
  constructor
  · rintro ⟨h, h'⟩
    induction h with
    | refl => exact .refl
    | tail h₁ h₂ ih =>
      refine (ih (.head h₂ h')).tail (h₂.resolve_right fun ⟨_, hi⟩ => ?_)
      exact hi.not_leadsTo (h'.trans h₁)
  · have : Std.Symm (IsMove (l := l)) := ⟨fun _ _ => IsMove.symm⟩
    exact fun h => ⟨hmono h, hmono (symm h)⟩

/-- Example. From every diagram a chain of steps leads to diagrams of the same link with any numbers
of further pairs of basepoints on the components. -/
theorem exists_leadsTo (P : LinkDiagram l) (n : Fin l → ℕ) : ∃ Q, LeadsTo P Q ∧
    ∀ c, {j | Q.component j = c}.ncard = {j | P.component j = c}.ncard + n c := by
  induction h : ∑ c, n c generalizing P n with
  | zero =>
    exact ⟨P, Relation.ReflTransGen.refl, fun c => by
      rw [(Finset.sum_eq_zero_iff.1 h) c (Finset.mem_univ c), add_zero]⟩
  | succ N ih =>
    obtain ⟨c, hc⟩ : ∃ c, n c ≠ 0 := by
      by_contra! h0
      simp [h0] at h
    obtain ⟨i, hi⟩ := P.component_surjective c
    obtain ⟨Q, hQ⟩ := P.exists_isFreeStabilisation i
    have hsum : ∑ d, Function.update n c (n c - 1) d = N := by
      have := Finset.add_sum_erase _ n (Finset.mem_univ c)
      rw [Finset.sum_update_of_mem (Finset.mem_univ c), Finset.sdiff_singleton_eq_erase]
      omega
    obtain ⟨R, hR, hR'⟩ := ih Q _ hsum
    refine ⟨R, Relation.ReflTransGen.head (Or.inr ⟨i, hQ⟩) hR, fun d => ?_⟩
    rw [hR', hQ.pairs_eq, hi]
    by_cases hd : d = c
    · subst hd
      rw [if_pos rfl, Function.update_self]
      omega
    · rw [if_neg hd, Function.update_of_ne hd, add_zero]

end Steps

section Examples

open HeegaardFloer FloerAnalysis.Grid Published5.LinkDiagram.Grid

/-- Two crossing circles on the sphere with one pair of basepoints inside both and one pair outside
both: a diagram of the unlink with two components. -/
noncomputable def unlink : LinkDiagram 2 where
  toPointedDiagram := crossedDiagram
  z := unlinkPoints
  component := id
  z_ne_w i := unlinkPoints_ne i i
  z_notMem := unlinkPoints_notMem
  lower_pair := unlinkPoints_mem_lower
  upper_pair := ⟨1, unlinkPoints_mem_upper, fun _ _ => Equiv.Perm.sameCycle_one.symm⟩
  component_surjective := Function.surjective_id

/-- Two crossing circles on the sphere with one basepoint in every region: a diagram of the unknot
with two pairs of basepoints. -/
noncomputable def unknot : LinkDiagram 1 where
  toPointedDiagram := crossedDiagram
  z := unknotPoints
  component _ := 0
  z_ne_w := unknotPoints_ne
  z_notMem := unknotPoints_notMem
  lower_pair := unknotPoints_mem_lower
  upper_pair := ⟨Equiv.swap 0 1, unknotPoints_mem_upper,
    fun i j => ⟨fun _ => sameCycle_swap i j, fun _ => rfl⟩⟩
  component_surjective _ := ⟨0, Subsingleton.elim _ _⟩

/-- Example. A knot may have a diagram with two pairs of basepoints. -/
theorem exists_knot_two_pairs : ∃ P : LinkDiagram 1, P.k = 2 :=
  ⟨unknot, rfl⟩

/-- If every component of the link carries one pair of basepoints only, then the two basepoints of a
pair are not separated by the upper circles either. -/
theorem z_mem_upper (P : LinkDiagram l) (h : P.k = l) (i : Fin P.k) :
    P.z i ∈ connectedComponentIn (⋃ j, range (P.upper j))ᶜ (P.w i) := by
  obtain ⟨ν, hν, hc⟩ := P.upper_pair
  have hinj : Function.Injective P.component :=
    ((Fintype.bijective_iff_surjective_and_card _).2 ⟨P.component_surjective, by simpa using h⟩).1
  have : ν i = i := (hinj ((hc i (ν i)).2 ⟨1, by simp⟩)).symm
  simpa only [this] using hν i

/-- Non-example. Diagrams of one link whose further pairs of basepoints lie on different components
are not connected by a chain of steps in either direction. -/
theorem exists_not_leadsTo : ∃ P Q : LinkDiagram 2, P.k = Q.k ∧ ¬ LeadsTo P Q ∧ ¬ LeadsTo Q P := by
  obtain ⟨P, hP⟩ := unlink.exists_isFreeStabilisation (0 : Fin 2)
  obtain ⟨Q, hQ⟩ := unlink.exists_isFreeStabilisation (1 : Fin 2)
  have hP' : ∀ c : Fin 2, {j | P.component j = c}.ncard =
      {j | unlink.component j = c}.ncard + if c = 0 then 1 else 0 := hP.pairs_eq
  have hQ' : ∀ c : Fin 2, {j | Q.component j = c}.ncard =
      {j | unlink.component j = c}.ncard + if c = 1 then 1 else 0 := hQ.pairs_eq
  refine ⟨P, Q, hP.k_eq.trans hQ.k_eq.symm, fun h => ?_, fun h => ?_⟩
  · simpa [hP', hQ'] using h.pairs_le 0
  · simpa [hP', hQ'] using h.pairs_le 1

/-- Three horizontal and three vertical circles on the torus, with one pair of basepoints on every
component of the link: the pair of component `τ i` lies in column `i` and row `τ i`. -/
noncomputable def grid (τ : Equiv.Perm (Fin 3)) : LinkDiagram 3 where
  toPointedDiagram := torusDiagram (rook τ) three_ne_zero
  z := secondPoint τ
  component := τ
  z_ne_w := secondPoint_ne τ
  z_notMem i := openSquare_subset_compl i (τ i) (secondPoint_mem_openSquare τ i)
  lower_pair i := mem_connectedComponentIn (squareCentre_mem_openSquare i (τ i))
    (secondPoint_mem_openSquare τ i) subset_union_left
  upper_pair := ⟨1, fun i => mem_connectedComponentIn (squareCentre_mem_openSquare i (τ i))
    (secondPoint_mem_openSquare τ i) subset_union_right,
    fun _ _ => τ.injective.eq_iff.trans Equiv.Perm.sameCycle_one.symm⟩
  component_surjective := τ.surjective

/-- Non-example. Free stabilisations respect the orientation of the surface: a free stabilisation of
a diagram need not be one of its mirror image, although a diffeomorphism identifies the circles and
the basepoints of the two diagrams. -/
theorem exists_mirror_not_isFreeStabilisation : ∃ (P P' Q : LinkDiagram 3) (i : Fin P.k)
    (i' : Fin P'.k) (e : P'.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ P.Surface),
    CarriesBasepoints P' P e ∅ ∧ e (P'.z i') = P.z i ∧
      (range fun a => range (e ∘ P'.lower a)) = range (range ∘ P.lower) ∧
      (range fun b => range (e ∘ P'.upper b)) = range (range ∘ P.upper) ∧
      IsFreeStabilisation P Q i ∧ ¬ IsFreeStabilisation P' Q i' := by
  obtain ⟨Q, hQ⟩ := (grid 1).exists_isFreeStabilisation (2 : Fin 3)
  refine ⟨grid 1, grid Fin.revPerm, Q, (2 : Fin 3), (0 : Fin 3), TorusSymmetries.reflection,
    fun c => ?_, ?_, ?_, range_reflection_vertical, hQ, fun h => ?_⟩
  · exact carriesBasepoints_of_equiv (P := grid Fin.revPerm) (Q := grid 1) Fin.revPerm
      (fun _ => rfl) (fun i => reflection_column i _ _ rfl) (fun i => reflection_column i _ _ rfl) c
  · exact reflection_column 0 _ _ rfl
  · exact congrArg range (funext range_reflection_horizontal)
  · obtain ⟨g, ho, hl, hu, hw⟩ := hQ.exists_diffeomorph_of_common h (by decide) fun a b hab =>
      disjoint_left.1 hab (mem_range_horizontal.2 rfl : AngleTorus.mk (gridAngle 3 b) _ ∈ _)
        (mem_range_vertical.2 rfl)
    have key : ∀ i j : Fin 3, Fin.rev i = j → j ≠ 2 →
        g (squareCentre 3 i (Fin.rev i)) = squareCentre 3 j j := fun i j hij hj => by
      obtain ⟨_, rfl, h⟩ := (hw j hj hj).le (mem_image_of_mem g (mem_image_of_mem _ hij))
      exact h.symm
    obtain ⟨p, hp⟩ := exists_det_nonpos hl hu (key 2 0 rfl (by decide)) (key 1 1 rfl (by decide))
    exact hp.not_gt (ho p trivial)

end Examples

end LinkDiagram

end Published5
