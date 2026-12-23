/-
Two surfaces with the same points on their spines.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.Proofs.SpineDisc
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.ArcSpineMaps
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.RenumberedSurface

/-!
# Surfaces with the same points on their spines

Two surfaces are cut through the same loops, up to their numbering, and through arcs which agree
on two sets of them.  Renumbering the second makes the numberings of the spines agree, so that
the two have increasing labels that agree along the spines and the same points there.  With a map
of the spines this is all that the class step asks for.

## Main results

* `TuraevViro.Surfaces.IsCutThrough.exists_renumbered`: the second surface renumbered, with the
  labels.
* `TuraevViro.Surfaces.IsStraight.of_equiv`, `TuraevViro.Surfaces.discOnLeft_iff_of_relabelling`:
  what renumbering keeps.
* `TuraevViro.Surfaces.IsCutThrough.samePoints`: the points on the spines.
* `TuraevViro.Surfaces.IsCutThrough.hasBandValue_of_arcs`: the class step along loops and arcs.
-/

open Function Set PreAbstractSimplicialComplex BordismB ShortProofs.TuraevViroExtended
  ShortProofs.TuraevViroExtended.Pieces AbstractSimplicialComplex
open scoped Manifold

noncomputable section

namespace TuraevViro.Surfaces

/-- **Increasing labels which agree along a map.**  The vertices of the receiving side may be
renumbered. -/
theorem exists_agreeing_labels {n n' : ℕ} (A : Set (Fin n)) {f : Fin n → Fin n'} (hf : InjOn f A) :
    ∃ (σ : Equiv.Perm (Fin n')) (ρ : Fin n → ℕ) (ρ' : Fin n' → ℕ),
      StrictMono ρ ∧ StrictMono ρ' ∧ ∀ x ∈ A, ρ' (σ (f x)) = ρ x := by
  classical
  let N := n' + 1
  let κ : Fin n' → ℕ := fun u =>
    if h : ∃ x ∈ A, f x = u then ((h.choose : ℕ) + 1) * N else (u : ℕ) + 1
  have hA : ∀ x ∈ A, κ (f x) = ((x : ℕ) + 1) * N := fun x hx => by
    have h : ∃ y ∈ A, f y = f x := ⟨x, hx, rfl⟩
    simp only [κ, dif_pos h, hf h.choose_spec.1 hx h.choose_spec.2]
  have hsmall : ∀ (u : Fin n') (x : ℕ), (u : ℕ) + 1 ≠ (x + 1) * N := fun u x e => by
    have h1 : N ≤ (x + 1) * N := Nat.le_mul_of_pos_left N (Nat.succ_pos x)
    have h2 := u.2
    omega
  have hκ : Injective κ := fun u u' e => by
    by_cases h : ∃ x ∈ A, f x = u <;> by_cases h' : ∃ x ∈ A, f x = u'
    · obtain ⟨x, hx, rfl⟩ := h
      obtain ⟨x', hx', rfl⟩ := h'
      rw [hA x hx, hA x' hx'] at e
      rw [Fin.ext (Nat.succ_injective (Nat.eq_of_mul_eq_mul_right (Nat.succ_pos n') e))]
    · obtain ⟨x, hx, rfl⟩ := h
      rw [hA x hx, show κ u' = _ from dif_neg h'] at e
      exact absurd e.symm (hsmall u' x)
    · obtain ⟨x', hx', rfl⟩ := h'
      rw [hA x' hx', show κ u = _ from dif_neg h] at e
      exact absurd e (hsmall u x')
    · rw [show κ u = _ from dif_neg h, show κ u' = _ from dif_neg h'] at e
      exact Fin.ext (Nat.succ_injective e)
  obtain ⟨σ, hσ⟩ := DefectTQFT.exists_perm_strictMono κ hκ
  refine ⟨σ, fun x => ((x : ℕ) + 1) * N, fun u => κ (σ.symm u), fun x y h => ?_, fun u u' h => ?_,
    fun x hx => by
      show κ (σ.symm (σ (f x))) = _
      rw [σ.symm_apply_apply, hA x hx]⟩
  · exact Nat.mul_lt_mul_of_pos_right (Nat.succ_lt_succ h) (Nat.succ_pos n')
  · by_contra hle
    rcases (not_lt.1 hle).lt_or_eq with hlt | heq
    · have := hσ _ _ hlt
      rw [σ.apply_symm_apply, σ.apply_symm_apply] at this
      exact lt_asymm h this
    · exact h.ne (σ.symm.injective (hκ heq)).symm

section Edges

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {T : TriangulationB X}
  {T' : TriangulationB Y}

/-- A parametrised edge along a renumbering of the vertices and a map of the space. -/
theorem isParametrisedEdge_of_equiv (τ : Fin T.numVertices ≃ Fin T'.numVertices) (h : X → Y)
    (hfaces : ∀ s, s.image τ ∈ T'.faces ↔ s ∈ T.faces)
    (hpt : ∀ (y : T.complex.stdRealization) (y' : T'.complex.stdRealization),
      (∀ u, (y' : Fin T'.numVertices → ℝ) (τ u) = (y : Fin T.numVertices → ℝ) u) →
        T'.toHomeomorph y' = h (T.toHomeomorph y))
    {v w : Fin T.numVertices} {α : ℝ → X} (he : IsParametrisedEdge T v w α) :
    IsParametrisedEdge T' (τ v) (τ w) (h ∘ α) := by
  obtain ⟨hne, hf, hα⟩ := he
  refine ⟨τ.injective.ne hne, by
    rw [← Finset.image_singleton, ← Finset.image_insert]; exact (hfaces _).2 hf,
    fun s hs hy => ?_⟩
  have hy₀ : (Pi.single v (1 - s) + Pi.single w s : Fin T.numVertices → ℝ) ∈
      T.complex.stdRealization := by
    refine closedFace_subset_realization T.complex hf ⟨⟨fun u => ?_, ?_⟩, fun u hu => ?_⟩
    · simp only [Pi.add_apply, Pi.single_apply]
      split_ifs <;> linarith [hs.1, hs.2]
    · simp [Finset.sum_add_distrib]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      simp [hu.1, hu.2]
  refine (hpt ⟨_, hy₀⟩ ⟨_, hy⟩ fun u => ?_).trans (congrArg h (hα s hs hy₀))
  simp only [Pi.add_apply, Pi.single_apply, τ.apply_eq_iff_eq]

open Classical in
/-- A straight triangulation stays straight when its vertices are renumbered. -/
theorem IsStraight.of_equiv {T' : TriangulationB X} {p : Fin T.numVertices → ℂ}
    (hp : IsStraight T p) (τ : Fin T.numVertices ≃ Fin T'.numVertices)
    (hfaces : ∀ s, s.image τ ∈ T'.faces ↔ s ∈ T.faces)
    (hpt : ∀ (y : T.complex.stdRealization) (y' : T'.complex.stdRealization),
      (∀ u, (y' : Fin T'.numVertices → ℝ) (τ u) = (y : Fin T.numVertices → ℝ) u) →
        T'.toHomeomorph y' = T.toHomeomorph y) :
    IsStraight T' (p ∘ τ.symm) := by
  have hback : ∀ y' : T'.complex.stdRealization, ∃ y : T.complex.stdRealization,
      ∀ u, (y' : Fin T'.numVertices → ℝ) (τ u) = (y : Fin T.numVertices → ℝ) u := fun y' => by
    obtain ⟨y, hy⟩ := HQFT.StateSum.exists_extend_mem_stdRealization (T' := T)
      τ.symm.injective (fun s hs => (hfaces _).1 (by
        rwa [Finset.image_image, τ.self_comp_symm, Finset.image_id])) y'
    exact ⟨y, fun u => by
      rw [congrFun hy u]
      conv_rhs => rw [← τ.symm_apply_apply u, τ.symm.injective.extend_apply]⟩
  refine ⟨fun s hs => ?_, fun y₁ y₂ e => ?_, fun x U hU => ?_⟩
  · have := hp.card_le (s.image τ.symm) ((hfaces _).1 (by
      rwa [Finset.image_image, τ.self_comp_symm, Finset.image_id]))
    rwa [Finset.card_image_of_injective _ τ.symm.injective] at this
  · obtain ⟨z₁, h₁⟩ := hback y₁
    obtain ⟨z₂, h₂⟩ := hback y₂
    have hsum : ∀ (y' : T'.complex.stdRealization) (y : T.complex.stdRealization),
        (∀ u, (y' : Fin T'.numVertices → ℝ) (τ u) = (y : Fin T.numVertices → ℝ) u) →
        ∑ v, (y' : Fin T'.numVertices → ℝ) v • (p ∘ τ.symm) v =
          ∑ v, (y : Fin T.numVertices → ℝ) v • p v := fun y' y h => by
      rw [← τ.sum_comp]
      simp [h]
    rw [hsum _ _ h₁, hsum _ _ h₂] at e
    exact T'.toHomeomorph.injective
      ((hpt z₁ y₁ h₁).trans ((congrArg _ (hp.injective _ _ e)).trans (hpt z₂ y₂ h₂).symm))
  · let H : T'.complex.stdRealization ≃ₜ T.complex.stdRealization :=
      T'.toHomeomorph.trans T.toHomeomorph.symm
    obtain ⟨V, hV, hVU, hcon, hne⟩ := hp.punctured (H x) (H.symm ⁻¹' U)
      (H.symm.continuous.continuousAt.preimage_mem_nhds (by rwa [H.symm_apply_apply]))
    refine ⟨H ⁻¹' V, H.continuous.continuousAt.preimage_mem_nhds hV,
      fun z hz => by simpa using hVU hz, ?_⟩
    have himg : H ⁻¹' V \ {x} = H.symm '' (V \ {H x}) := by
      rw [H.symm.image_eq_preimage_symm]
      ext z
      simp
    rw [himg]
    exact ⟨hcon.image _ H.symm.continuous.continuousOn, hne.image _⟩

/-- The barycentric point of two vertices. -/
theorem map_vecCons_pair {n : ℕ} (i j : Fin n) (z : stdSimplex ℝ (Fin 2)) :
    (stdSimplex.map ![i, j] z : Fin n → ℝ) =
      Pi.single i ((z : Fin 2 → ℝ) 0) + Pi.single j ((z : Fin 2 → ℝ) 1) := by
  funext u
  simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter,
    Fin.sum_univ_two, Pi.add_apply, Pi.single_apply]
  simp [eq_comm]
  rfl

end Edges

/-- **The same points on labelled edges which are parametrised alike.** -/
theorem samePoints_of_parametrised {X : Type*} [TopologicalSpace X] {T T' : TriangulationB X}
    {V : Type*} [LinearOrder V] {ρ : Fin T.numVertices → V} {ρ' : Fin T'.numVertices → V}
    (hρ : Injective ρ) (hρ' : Injective ρ') {E : Set (Finset V)}
    (h : ∀ e ∈ E, ∃ v w v' w' α, ρ v = ρ' v' ∧ ρ w = ρ' w' ∧ e = {ρ v, ρ w} ∧
      IsParametrisedEdge T v w α ∧ IsParametrisedEdge T' v' w' α) :
    SamePoints T T' ρ ρ' E := by
  intro i j i' j' hi hj he z hz hz'
  obtain ⟨v, w, v', w', α, hv, hw, e, hp, hp'⟩ := h _ he
  have hz01 : (z : Fin 2 → ℝ) 0 + (z : Fin 2 → ℝ) 1 = 1 := by
    rw [← Fin.sum_univ_two]; exact z.2.2
  have h0 : 0 ≤ (z : Fin 2 → ℝ) 0 := z.2.1 0
  have h1 : 0 ≤ (z : Fin 2 → ℝ) 1 := z.2.1 1
  have e1 : i = v ∨ i = w := by
    have : ρ i ∈ ({ρ v, ρ w} : Finset V) := e ▸ by simp
    simpa [hρ.eq_iff] using this
  have e2 : j = v ∨ j = w := by
    have : ρ j ∈ ({ρ v, ρ w} : Finset V) := e ▸ by simp
    simpa [hρ.eq_iff] using this
  have hij : i ≠ j := fun hij => hp.1 (by
    subst hij
    have hv' : ρ v ∈ ({ρ i, ρ i} : Finset V) := by rw [e]; simp
    have hw' : ρ w ∈ ({ρ i, ρ i} : Finset V) := by rw [e]; simp
    simp [hρ.eq_iff] at hv' hw'
    exact hv'.trans hw'.symm)
  have hfirst : (z : Fin 2 → ℝ) 0 = 1 - (z : Fin 2 → ℝ) 1 := by linarith
  have hsecond : (z : Fin 2 → ℝ) 1 = 1 - (z : Fin 2 → ℝ) 0 := by linarith
  rcases e1 with rfl | rfl <;> rcases e2 with rfl | rfl
  · exact absurd rfl hij
  · obtain rfl := hρ' (hi.symm.trans hv)
    obtain rfl := hρ' (hj.symm.trans hw)
    have hmap : ∀ {m : ℕ} (a b : Fin m), (stdSimplex.map ![a, b] z : Fin m → ℝ) =
        Pi.single a (1 - (z : Fin 2 → ℝ) 1) + Pi.single b ((z : Fin 2 → ℝ) 1) := fun a b => by
      rw [map_vecCons_pair, hfirst]
    have hs : (z : Fin 2 → ℝ) 1 ∈ Icc (0 : ℝ) 1 := ⟨h1, by linarith⟩
    exact ((congrArg _ (Subtype.ext (hmap i j))).trans (hp.2.2 _ hs (hmap i j ▸ hz))).trans
      ((congrArg _ (Subtype.ext (hmap i' j'))).trans (hp'.2.2 _ hs (hmap i' j' ▸ hz'))).symm
  · obtain rfl := hρ' (hi.symm.trans hw)
    obtain rfl := hρ' (hj.symm.trans hv)
    have hmap : ∀ {m : ℕ} (a b : Fin m), (stdSimplex.map ![a, b] z : Fin m → ℝ) =
        Pi.single b (1 - (z : Fin 2 → ℝ) 0) + Pi.single a ((z : Fin 2 → ℝ) 0) := fun a b => by
      rw [map_vecCons_pair, hsecond, add_comm]
    have hs : (z : Fin 2 → ℝ) 0 ∈ Icc (0 : ℝ) 1 := ⟨h0, by linarith⟩
    exact ((congrArg _ (Subtype.ext (hmap i j))).trans (hp.2.2 _ hs (hmap i j ▸ hz))).trans
      ((congrArg _ (Subtype.ext (hmap i' j'))).trans (hp'.2.2 _ hs (hmap i' j' ▸ hz'))).symm
  · exact absurd rfl hij

variable {n k k' N : ℕ} {M : BordismB.ClosedOrientedManifold 1}
  {S : BordismB (BordismB.ClosedOrientedManifold.empty 1) M}
  {ℓ : Fin n → ℝ → M.carrier} {γ : Fin k → ℝ → S.carrier} {κ : Type} {q : κ → M.carrier}
  {U : SurfaceTriangulation false S q} {φ : Fin (n * N) → Fin U.triangulation.numVertices}
  {v : Fin k → ℕ → Fin U.triangulation.numVertices}
  {ℓ' : Fin n → ℝ → M.carrier} {γ' : Fin k' → ℝ → S.carrier}
  {U' : SurfaceTriangulation false S q} {φ' : Fin (n * N) → Fin U'.triangulation.numVertices}
  {v' : Fin k' → ℕ → Fin U'.triangulation.numVertices}

/-- The side of the disc along a loop is kept by a renumbering. -/
theorem discOnLeft_iff_of_relabelling
    (τ : Fin U.triangulation.numVertices ≃ Fin U'.triangulation.numVertices)
    (h : IsRelabelling U.closure U'.closure τ (Equiv.refl κ)) (σ : Equiv.Perm (Fin n))
    (hφ : ∀ j a, φ' (finProdFinEquiv (j, a)) = τ (φ (finProdFinEquiv (σ j, a)))) (j : Fin n) :
    DiscOnLeft U' φ' j ↔ DiscOnLeft U φ (σ j) := by
  have key : ∀ d : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
      (∃ i, U'.closure.face (h.mapDart d) = Sum.inr i) ↔ ∃ i, U.closure.face d = Sum.inr i := by
    intro d
    rw [← h.mapFaceFun_face]
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨i', rfl⟩ := (Equiv.refl κ).surjective i
      exact ⟨i', h.bijective_mapFaceFun.1 (hi.trans (h.mapFaceFun_inr i').symm)⟩
    · rintro ⟨i, hi⟩
      exact ⟨_, by rw [hi, h.mapFaceFun_inr]⟩
  refine ⟨fun hl a d hd => (key d).1 (hl a _ ?_), fun hl a d hd => ?_⟩
  · show (τ d.1.1, τ d.1.2) = _
    rw [hd, hφ, hφ]
  · obtain ⟨d, rfl⟩ := h.mapDart.surjective d
    refine (key d).2 (hl a d (Prod.ext (τ.injective ?_) (τ.injective ?_)))
    · exact (congrArg Prod.fst hd).trans (hφ j a)
    · exact (congrArg Prod.snd hd).trans (hφ j (stepSucc a))

variable (hcut : IsCutThrough U ℓ γ N φ v) (hcut' : IsCutThrough U' ℓ' γ' N φ' v')

include hcut hcut' in
/-- **The second surface renumbered, with agreeing labels.**  Its loops take the numbers of the
first. -/
theorem IsCutThrough.exists_renumbered {st en : Fin k → Fin n} (hap : IsApart φ v st en)
    {st' en' : Fin k' → Fin n} (hap' : IsApart φ' v' st' en') {σ : Equiv.Perm (Fin n)}
    (hℓ : ∀ j, ℓ' (σ j) = ℓ j) {τ : Fin k → Fin k'} {A : Finset (Fin k)} {A' : Finset (Fin k')}
    (hτ : BijOn τ A A') (hst : ∀ i ∈ A, st' (τ i) = σ (st i))
    (hen : ∀ i ∈ A, en' (τ i) = σ (en i)) (hN : 0 < N) (j₀ : Fin n) :
    ∃ (U'' : SurfaceTriangulation false S q)
      (e : Fin U'.triangulation.numVertices ≃ Fin U''.triangulation.numVertices)
      (φ'' : Fin (n * N) → Fin U''.triangulation.numVertices)
      (ρ : Fin U.triangulation.numVertices → ℕ) (ρ'' : Fin U''.triangulation.numVertices → ℕ),
      IsRelabelling U'.closure U''.closure e (Equiv.refl κ) ∧
      (∀ s, s.image e ∈ U''.triangulation.faces ↔ s ∈ U'.triangulation.faces) ∧
      (∀ (y : U'.triangulation.complex.stdRealization)
        (y' : U''.triangulation.complex.stdRealization),
        (∀ u, (y' : Fin U''.triangulation.numVertices → ℝ) (e u) =
          (y : Fin U'.triangulation.numVertices → ℝ) u) →
        U''.triangulation.toHomeomorph y' = U'.triangulation.toHomeomorph y) ∧
      (∀ a b c, U''.triangulation.IsPositiveOrdering S.orientation ![e a, e b, e c] ↔
        U'.triangulation.IsPositiveOrdering S.orientation ![a, b, c]) ∧
      (∀ j a, φ'' (finProdFinEquiv (j, a)) = e (φ' (finProdFinEquiv (σ j, a)))) ∧
      IsCutThrough U'' ℓ γ' N φ'' (fun i a => e (v' i a)) ∧
      IsApart φ'' (fun i a => e (v' i a)) (σ.symm ∘ st') (σ.symm ∘ en') ∧
      StrictMono ρ ∧ StrictMono ρ'' ∧ (∀ m, ρ'' (φ'' m) = ρ (φ m)) ∧
      ∀ i ∈ A, ∀ a ≤ N, ρ'' (e (v' (τ i) a)) = ρ (v i a) := by
  classical
  obtain ⟨f, hfφ, hfv, hfinj⟩ := hcut.exists_vertexMap hap hcut' hap' hτ hst hen hN j₀
  obtain ⟨π, ρ, ρ₀, hρ, hρ₀, hlab⟩ := exists_agreeing_labels _ hfinj
  obtain ⟨U'', e, hle, hrel, hfaces, hpt, hpos⟩ := exists_renumberedSurface U' π
  have hlt : ∀ u w, e u < e w ↔ π u < π w := fun u w => by
    rw [← not_le, ← not_le, hle]
  let φ'' : Fin (n * N) → Fin U''.triangulation.numVertices := fun m =>
    e (φ' (finProdFinEquiv (σ (finProdFinEquiv.symm m).1, (finProdFinEquiv.symm m).2)))
  have hφ'' : ∀ j a, φ'' (finProdFinEquiv (j, a)) = e (φ' (finProdFinEquiv (σ j, a))) :=
    fun j a => by
      show e (φ' _) = _
      rw [Equiv.symm_apply_apply]
  let ρ'' : Fin U''.triangulation.numVertices → ℕ := fun u => ρ₀ (π (e.symm u))
  have hρ'' : StrictMono ρ'' := fun u w huw => hρ₀ ((hlt _ _).1 (by
    rwa [e.apply_symm_apply, e.apply_symm_apply]))
  have hlabφ : ∀ m, ρ'' (φ'' m) = ρ (φ m) := fun m => by
    obtain ⟨⟨j, a⟩, rfl⟩ := finProdFinEquiv.surjective m
    show ρ₀ (π (e.symm (φ'' (finProdFinEquiv (j, a))))) = _
    rw [hφ'', e.symm_apply_apply, ← hfφ]
    exact hlab _ (Or.inl (mem_range_self _))
  have hlabv : ∀ i ∈ A, ∀ a ≤ N, ρ'' (e (v' (τ i) a)) = ρ (v i a) := fun i hi a ha => by
    show ρ₀ (π (e.symm (e (v' (τ i) a)))) = _
    rw [e.symm_apply_apply, ← hfv i hi a ha]
    exact hlab _ (hcut.mem_spineVertices_arc hap hN hi ha)
  have hrange : ∀ u, e u ∈ range φ'' ↔ u ∈ range φ' := fun u => by
    constructor
    · rintro ⟨m, hm⟩
      exact ⟨_, e.injective hm⟩
    · rintro ⟨m, rfl⟩
      obtain ⟨⟨j, a⟩, rfl⟩ := finProdFinEquiv.surjective m
      exact ⟨finProdFinEquiv (σ.symm j, a), by rw [hφ'', σ.apply_symm_apply]⟩
  have hedge : ∀ {v₀ w₀ : Fin U'.triangulation.numVertices} {α : ℝ → S.carrier},
      IsParametrisedEdge U'.triangulation v₀ w₀ α →
      IsParametrisedEdge U''.triangulation (e v₀) (e w₀) α :=
    fun h => isParametrisedEdge_of_equiv e id hfaces hpt h
  refine ⟨U'', e, φ'', ρ, ρ'', hrel, hfaces, hpt, hpos, hφ'',
    ⟨fun m m' h => ?_, fun j a ha => ?_, fun i a ha => hedge (hcut'.arc i a ha), fun s hs hx => ?_⟩,
    ⟨fun i a h0 h => fun hr => hap'.notMem_range i a h0 h ((hrange _).1 hr),
      fun i i' a b h0 h hb h' => hap'.eq_of_eq i i' a b h0 h hb (e.injective h'),
      fun i h => ?_, fun i h => ?_⟩, hρ, hρ'', hlabφ, hlabv⟩
  · exact hρ''.lt_iff_lt.1 (by rw [hlabφ, hlabφ]; exact hρ (hcut.strictMono h))
  · have h := hedge (hcut'.circle (σ j) a ha)
    rw [hℓ] at h
    rwa [hφ'', hφ'']
  · have hs' : s.image e.symm ∈ U'.triangulation.faces := (hfaces _).1 (by
      rwa [Finset.image_image, e.self_comp_symm, Finset.image_id])
    have hback : ∀ t, s.image e.symm = t → s = t.image e := fun t ht => by
      rw [← ht, Finset.image_image, e.self_comp_symm, Finset.image_id]
    rcases hcut'.full _ hs' (fun x hx' => by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx'
        refine (hx u hu).imp (fun hr => (hrange _).1 (by rwa [e.apply_symm_apply])) ?_
        rintro ⟨i, a, ha, rfl⟩
        exact ⟨i, a, ha, e.symm_apply_apply _⟩) with h | ⟨i, a, ha, h⟩ | ⟨j, a, ha, h⟩
    · rw [Finset.card_image_of_injective _ e.symm.injective] at h
      exact Or.inl h
    · exact Or.inr (Or.inl ⟨i, a, ha, by
        rw [hback _ h, Finset.image_insert, Finset.image_singleton]⟩)
    · exact Or.inr (Or.inr ⟨σ.symm j, a, ha, by
        rw [hback _ h, Finset.image_insert, Finset.image_singleton, hφ'', hφ'',
          σ.apply_symm_apply]⟩)
  · rw [hap'.start i h, hφ'', comp_apply, σ.apply_symm_apply]
  · rw [hap'.finish i h, hφ'', comp_apply, σ.apply_symm_apply]

/-- **The same points along loops and arcs.** -/
theorem IsCutThrough.samePoints (hcut : IsCutThrough U ℓ γ N φ v)
    (hcut' : IsCutThrough U' ℓ γ' N φ' v') {τ : Fin k → Fin k'} {A : Finset (Fin k)}
    {A' : Finset (Fin k')} (hτ : BijOn τ A A')
    (hγ : ∀ i ∈ A, ∀ t ∈ Icc (0 : ℝ) 1, γ' (τ i) t = γ i t) {V : Type*} [LinearOrder V]
    {ρ : Fin U.triangulation.numVertices → V} {ρ' : Fin U'.triangulation.numVertices → V}
    (hρ : Injective ρ) (hρ' : Injective ρ') (hlabφ : ∀ m, ρ' (φ' m) = ρ (φ m))
    (hlabv : ∀ i ∈ A, ∀ a ≤ N, ρ' (v' (τ i) a) = ρ (v i a)) :
    SamePoints U.triangulation U'.triangulation ρ ρ'
      {e | ∃ d : U'.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
        d.edge ∈ spineEdges U' φ' v' A' ∧ e = {ρ' d.1.1, ρ' d.1.2}} := by
  refine samePoints_of_parametrised hρ hρ' fun e ⟨d, hd, he⟩ => ?_
  rcases edge_mem_spineEdges.1 hd with ⟨j, a, h⟩ | ⟨i', hi', a, ha, h⟩
  · refine ⟨_, _, _, _, _, (hlabφ _).symm, (hlabφ _).symm, ?_, hcut.circle j a a.2,
      hcut'.circle j a a.2⟩
    rcases h with h | h
    · rw [he, h, hlabφ, hlabφ]; rfl
    · rw [he, h, hlabφ, hlabφ, Finset.pair_comm]; rfl
  · obtain ⟨i, hi, rfl⟩ := hτ.surjOn hi'
    refine ⟨_, _, _, _, _, (hlabv i hi a ha.le).symm, (hlabv i hi (a + 1) ha).symm, ?_,
      hcut.arc i a ha, ?_⟩
    · rcases h with h | h
      · rw [he, h, hlabv i hi a ha.le, hlabv i hi (a + 1) ha]
      · rw [he, h, hlabv i hi a ha.le, hlabv i hi (a + 1) ha, Finset.pair_comm]
    · obtain ⟨h1, h2, h3⟩ := hcut'.arc (τ i) a ha
      refine ⟨h1, h2, fun s hs hy => (h3 s hs hy).trans (hγ i hi _ ?_)⟩
      have hN : (0 : ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt ha
      have hle : ((a : ℝ) + 1) ≤ N := by exact_mod_cast ha
      exact ⟨div_nonneg (by linarith [hs.1, (Nat.cast_nonneg a : (0 : ℝ) ≤ a)]) hN.le,
        (div_le_one hN).2 (by linarith [hs.2])⟩

section ClassStep

open CategoryTheory hiding SimpleClass
open MonoidalCategory TensorCat StateSum StringNet

universe w₁ v₁ u₁

variable {k₀ : Type w₁} [Field k₀] [IsAlgClosed k₀] {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  [Linear k₀ C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k₀ C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k₀ C] [Fintype κ]
  (Y : κ → Center C)
  (r : {r : SimpleClass C → k₀ // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (SimpleClass.dual k₀ i) = r i) ∧ r (SimpleClass.unit k₀ C) = 1})
  (D : {D : k₀ // TensorCat.IsGlobalDimension k₀ C D})
  {Rm : Type} [Finite Rm] {ι'' : Type*} {Sh : BandShape C Rm ι''} [Fintype ι''] {σ' : ι'' → κ}
  {V : Type*} {ΓV : Set (V × V)} {S₀ : BordismB (BordismB.ClosedOrientedManifold.empty 1) M}
  {W : TwoBordism S₀ S} {T₀ : SurfaceTriangulation false S₀ q} {jV : Rm → V × V}
  {F₀ : (∀ lam x, 𝟙_ C ⟶ Sh.rootObj lam x) →
    (∀ lam i, (𝟙_ C ⟶ Sh.discObj lam i) →ₗ[k₀] k₀) → (T₀.closure.space k₀ Y →ₗ[k₀] k₀)}

open Classical in
/-- **The class step along loops and arcs.**  Two planar surfaces are cut through the same loops
and arcs, as far as the spines go, with agreeing labels, and `g` maps the spines. -/
theorem IsCutThrough.hasBandValue_of_arcs [Nonempty κ] [LinearOrder V] [Infinite V]
    [PreconnectedSpace S.carrier] (hD : D.1 ≠ 0) (hT₀ : T₀.IsChordFree)
    {F : S.carrier → ℂ} (hF : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) 1 F) (hFi : Injective F)
    (hFd : ∀ z, Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) F z))
    (hcut : IsCutThrough U ℓ γ N φ v) (hcut' : IsCutThrough U' ℓ γ' N φ' v')
    {st en : Fin k → Fin n} (hap : IsApart φ v st en)
    {st' en' : Fin k' → Fin n} (hap' : IsApart φ' v' st' en') (hN : 2 < N)
    {τ : Fin k → Fin k'} {A : Finset (Fin k)} {A' : Finset (Fin k')} (hτ : BijOn τ A A')
    (hγ : ∀ i ∈ A, ∀ t ∈ Icc (0 : ℝ) 1, γ' (τ i) t = γ i t)
    (hs : IsSphereSpine U.closure.toMap (range Sum.inl) (spineEdges U φ v A))
    (hs' : IsSphereSpine U'.closure.toMap (range Sum.inl) (spineEdges U' φ' v' A'))
    {f : Fin U.triangulation.numVertices → Fin U'.triangulation.numVertices}
    (hfφ : ∀ j a, f (φ (finProdFinEquiv (j, a))) = φ' (finProdFinEquiv (j, a)))
    (hfv : ∀ i ∈ A, ∀ a ≤ N, f (v i a) = v' (τ i) a)
    {g : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart →
      U'.triangulation.complex.toPreAbstractSimplicialComplex.Dart}
    (hgf : ∀ d : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
      d.edge ∈ spineEdges U φ v A → (g d).1 = (f d.1.1, f d.1.2))
    (hg : IsSpineMap U.closure.toMap (range Sum.inl) (spineEdges U φ v A)
      U'.closure.toMap (range Sum.inl) (spineEdges U' φ' v' A') g)
    {ρ : Fin U.triangulation.numVertices → V} {ρ' : Fin U'.triangulation.numVertices → V}
    (hρ : StrictMono ρ) (hρ' : StrictMono ρ') (hlabφ : ∀ m, ρ' (φ' m) = ρ (φ m))
    (hlabv : ∀ i ∈ A, ∀ a ≤ N, ρ' (v' (τ i) a) = ρ (v i a))
    (hΓV : ∀ e ∈ ΓV, e.1 ∈ ρ' '' spineVertices φ' v' A' ∧ e.2 ∈ ρ' '' spineVertices φ' v' A')
    (h : HasBandValue W T₀ Y r D Sh σ' ΓV jV F₀ U ρ) :
    HasBandValue W T₀ Y r D Sh σ' ΓV jV F₀ U' ρ' := by
  have hvert : {x | OnSpine U'.closure.toMap (spineEdges U' φ' v' A') x} = spineVertices φ' v' A' :=
    Set.ext fun x => hcut'.onSpine_iff hap' hN x
  refine hasBandValue_of_spineMap Y r D hD hT₀ hF hFi hFd hρ hρ' (hcut.isFullSpine hap hN) hs
    (hcut'.isFullSpine hap' hN) hs' hg (fun d hd => ?_)
    (hcut.samePoints hcut' hτ hγ hρ.injective hρ'.injective hlabφ hlabv)
    (fun e he => hvert.symm ▸ hΓV e he) h
  rw [show (g d).1.1 = f d.1.1 from congrArg Prod.fst (hgf d hd)]
  rcases (hcut.onSpine_iff hap hN _).1 (⟨d, rfl, hd⟩ : OnSpine U.closure.toMap _ d.1.1) with
    ⟨m, hm⟩ | ⟨i, hi, a, -, ha, hm⟩
  · obtain ⟨⟨j, a⟩, rfl⟩ := finProdFinEquiv.surjective m
    rw [← hm, hfφ, hlabφ]
  · rw [hm, hfv i hi a ha.le, hlabv i hi a ha.le]

end ClassStep

end TuraevViro.Surfaces
