/-
Surfaces cut through arcs with the vertices along the arcs numbered alike.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.AgreeOnCircles
import Canon.Lemmas.Triangulation.Amalgam
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.PieceSpineMaps
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.PieceSpines
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.SpineSamePoints

/-!
# Arcs numbered alike

A surface cut through loops and arcs has a numbering with the vertices of the loops first, in
their order, and those inside the arcs after them, increasing along every arc.  So every arc is
numbered like every other, and maps of spines that carry arcs to arcs keep the order of the two
ends of each step.

## Main results

* `TuraevViro.Surfaces.IsCutThrough.exists_numberedAlike`: the numbering.
* `ShortProofs.TuraevViroExtended.exists_braidSurface_numberedAlike`: surfaces for the braiding.
-/

open Function Set BordismB TuraevViro AbstractSimplicialComplex ShortProofs.TuraevViroExtended
  ShortProofs.TuraevViroExtended.Pieces
open scoped Manifold ContDiff

noncomputable section

namespace TuraevViro.Surfaces

variable {n k N : ℕ} {M : BordismB.ClosedOrientedManifold 1}
  {S : BordismB (BordismB.ClosedOrientedManifold.empty 1) M}
  {ℓ : Fin n → ℝ → M.carrier} {γ : Fin k → ℝ → S.carrier} {κ : Type} {q : κ → M.carrier}
  {U : SurfaceTriangulation false S q} {φ : Fin (n * N) → Fin U.triangulation.numVertices}
  {v : Fin k → ℕ → Fin U.triangulation.numVertices}

/-- A renumbered surface of a chord-free one is chord-free. -/
theorem isChordFree_of_equiv {U₁ : SurfaceTriangulation false S q}
    (e : Fin U.triangulation.numVertices ≃ Fin U₁.triangulation.numVertices)
    (hfaces : ∀ s, s.image e ∈ U₁.triangulation.faces ↔ s ∈ U.triangulation.faces)
    (hpt : ∀ (y : U.triangulation.complex.stdRealization)
      (y' : U₁.triangulation.complex.stdRealization),
      (∀ u, (y' : Fin U₁.triangulation.numVertices → ℝ) (e u) =
        (y : Fin U.triangulation.numVertices → ℝ) u) →
      U₁.triangulation.toHomeomorph y' = U.triangulation.toHomeomorph y)
    (h : U.IsChordFree) : U₁.IsChordFree := by
  have hiff : ∀ s, U₁.OnCircles (s.image e) ↔ U.OnCircles s := fun s => by
    constructor
    · rintro ⟨x, y, ⟨hx, hxy⟩, hpos⟩
      obtain ⟨z, hz⟩ := HQFT.StateSum.exists_extend_mem_stdRealization (T' := U.triangulation)
        e.symm.injective (fun s hs => (hfaces _).1 (by
          rwa [Finset.image_image, e.self_comp_symm, Finset.image_id])) ⟨_, hx⟩
      have hv : ∀ u, (x : Fin U₁.triangulation.numVertices → ℝ) (e u) = z.1 u := fun u => by
        rw [congrFun hz u]
        conv_rhs => rw [← e.symm_apply_apply u, e.symm.injective.extend_apply]
      have hzs : (z.1 : Fin U.triangulation.numVertices → ℝ) ∈ stdSimplex ℝ _ :=
        ⟨fun u => hv u ▸ x.2.1 _, by
          rw [show (∑ u, z.1 u) = ∑ u, (x : Fin U₁.triangulation.numVertices → ℝ) (e u) from
            Finset.sum_congr rfl fun u _ => (hv u).symm, e.sum_comp]
          exact x.2.2⟩
      exact ⟨⟨z.1, hzs⟩, y, ⟨z.2, (hpt z ⟨_, hx⟩ hv).symm.trans hxy⟩, fun w hw => by
        show 0 < z.1 w
        rw [← hv w]
        exact hpos _ (Finset.mem_image_of_mem _ hw)⟩
    · rintro ⟨x, y, ⟨hx, hxy⟩, hpos⟩
      obtain ⟨z, hz⟩ := HQFT.StateSum.exists_extend_mem_stdRealization (T' := U₁.triangulation)
        e.injective (fun s hs => (hfaces s).2 hs) ⟨_, hx⟩
      have hv : ∀ u, z.1 (e u) = (x : Fin U.triangulation.numVertices → ℝ) u := fun u =>
        (congrFun hz _).trans (e.injective.extend_apply _ _ u)
      have hzs : (z.1 : Fin U₁.triangulation.numVertices → ℝ) ∈ stdSimplex ℝ _ :=
        ⟨fun u => by obtain ⟨u, rfl⟩ := e.surjective u; exact (hv u).symm ▸ x.2.1 _, by
          rw [← e.sum_comp, Finset.sum_congr rfl fun u _ => hv u]
          exact x.2.2⟩
      refine ⟨⟨z.1, hzs⟩, y, ⟨z.2, (hpt ⟨_, hx⟩ z hv).trans hxy⟩, fun w hw => ?_⟩
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hw
      show 0 < z.1 (e u)
      rw [hv]
      exact hpos u hu
  intro a ha hv
  have ha' : a = (a.image e.symm).image e := by
    rw [Finset.image_image, e.self_comp_symm, Finset.image_id]
  rw [ha', hiff]
  refine h _ ((hfaces _).1 (ha' ▸ ha)) fun w hw => ?_
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hw
  rw [← hiff, Finset.image_singleton, e.apply_symm_apply]
  exact hv u hu

/-- A renumbered surface of class `C¹` is of class `C¹`. -/
theorem isOfClass_of_equiv {U₁ : SurfaceTriangulation false S q}
    (e : Fin U.triangulation.numVertices ≃ Fin U₁.triangulation.numVertices)
    (hfaces : ∀ s, s.image e ∈ U₁.triangulation.faces ↔ s ∈ U.triangulation.faces)
    (hpt : ∀ (y : U.triangulation.complex.stdRealization)
      (y' : U₁.triangulation.complex.stdRealization),
      (∀ u, (y' : Fin U₁.triangulation.numVertices → ℝ) (e u) =
        (y : Fin U.triangulation.numVertices → ℝ) u) →
      U₁.triangulation.toHomeomorph y' = U.triangulation.toHomeomorph y)
    (h : U.triangulation.IsOfClass (𝓡∂ 2) 1) : U₁.triangulation.IsOfClass (𝓡∂ 2) 1 := by
  refine ⟨le_rfl, fun s hs => ?_⟩
  obtain ⟨t, rfl⟩ : ∃ t, t.image e = s := ⟨s.image e.symm, by
    rw [Finset.image_image, e.self_comp_symm, Finset.image_id]⟩
  exact TriangulationB.exists_classFun_of_piece (T₀ := U.triangulation) (T := U₁.triangulation)
    (j := id) e.injective contMDiff_id (fun p => by rw [mfderiv_id]; exact Function.injective_id)
    hpt h ((hfaces t).1 hs)

/-- **A numbering with all arcs numbered alike**: the loops first, each arc increasing inside. -/
theorem IsCutThrough.exists_numberedAlike (hcut : IsCutThrough U ℓ γ N φ v)
    {st en : Fin k → Fin n} (hap : IsApart φ v st en) (hN : 1 < N) :
    ∃ (U₁ : SurfaceTriangulation false S q)
      (e : Fin U.triangulation.numVertices ≃ Fin U₁.triangulation.numVertices),
      IsRelabelling U.closure U₁.closure e (Equiv.refl κ) ∧
      (∀ s, s.image e ∈ U₁.triangulation.faces ↔ s ∈ U.triangulation.faces) ∧
      (∀ (y : U.triangulation.complex.stdRealization)
        (y' : U₁.triangulation.complex.stdRealization),
        (∀ u, (y' : Fin U₁.triangulation.numVertices → ℝ) (e u) =
          (y : Fin U.triangulation.numVertices → ℝ) u) →
        U₁.triangulation.toHomeomorph y' = U.triangulation.toHomeomorph y) ∧
      (∀ a b c, U₁.triangulation.IsPositiveOrdering S.orientation ![e a, e b, e c] ↔
        U.triangulation.IsPositiveOrdering S.orientation ![a, b, c]) ∧
      IsCutThrough U₁ ℓ γ N (e ∘ φ) (fun i a => e (v i a)) ∧
      IsApart (e ∘ φ) (fun i a => e (v i a)) st en ∧
      ∀ i a, a < N → (e (v i a) < e (v i (a + 1)) ↔ a + 1 ≠ N) := by
  classical
  let key : Fin U.triangulation.numVertices → ℕ ×ₗ ℕ := fun x =>
    toLex (if x ∈ range φ then 0 else
      if h : ∃ a, 0 < a ∧ a < N ∧ ∃ i, x = v i a then h.choose else N, (x : ℕ))
  obtain ⟨π, hπ⟩ := DefectTQFT.exists_perm_strictMono key
    fun x y h => Fin.ext (Prod.ext_iff.1 (toLex.injective h)).2
  have hkey : ∀ i a, 0 < a → a < N → key (v i a) = toLex (a, (v i a : ℕ)) := fun i a h0 h => by
    have hex : ∃ b, 0 < b ∧ b < N ∧ ∃ i', v i a = v i' b := ⟨a, h0, h, i, rfl⟩
    obtain ⟨hb0, hb, i', he⟩ := hex.choose_spec
    simp only [key, if_neg (hap.notMem_range i a h0 h), dif_pos hex,
      ← (hap.eq_of_eq i i' a _ h0 h hb.le he).2]
  have hloop : ∀ m, key (φ m) = toLex (0, (φ m : ℕ)) := fun m => by
    simp only [key, if_pos (mem_range_self m)]
  obtain ⟨U₁, e, hle, hrel, hfaces, hpt, hpos⟩ := exists_renumberedSurface U π
  have hlt : ∀ u w, key u < key w → e u < e w := fun u w h => by
    rw [← not_le, hle, not_le]
    exact hπ u w h
  have hedge : ∀ {v₀ w₀ : Fin U.triangulation.numVertices} {α : ℝ → S.carrier},
      IsParametrisedEdge U.triangulation v₀ w₀ α →
      IsParametrisedEdge U₁.triangulation (e v₀) (e w₀) α :=
    fun h => isParametrisedEdge_of_equiv e id hfaces hpt h
  refine ⟨U₁, e, hrel, hfaces, hpt, hpos, ⟨fun m m' h => hlt _ _ ?_,
    fun j a ha => hedge (hcut.circle j a ha), fun i a ha => hedge (hcut.arc i a ha),
    fun s hs hx => ?_⟩, ⟨fun i a h0 h ⟨m, hm⟩ => hap.notMem_range i a h0 h ⟨m, e.injective hm⟩,
      fun i i' a b h0 h hb he => hap.eq_of_eq i i' a b h0 h hb (e.injective he),
      fun i h => congrArg e (hap.start i h), fun i h => congrArg e (hap.finish i h)⟩,
    fun i a ha => ?_⟩
  · rw [hloop, hloop]
    exact Prod.Lex.lt_iff.2 (Or.inr ⟨rfl, hcut.strictMono h⟩)
  · have hback : ∀ t, s.image e.symm = t → s = t.image e := fun t ht => by
      rw [← ht, Finset.image_image, e.self_comp_symm, Finset.image_id]
    rcases hcut.full (s.image e.symm) ((hfaces _).1 (hback _ rfl ▸ hs)) (fun x hx' => by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx'
        refine (hx u hu).imp (fun ⟨m, hm⟩ => ⟨m, by rw [← hm]; simp⟩) ?_
        rintro ⟨i, a, ha, rfl⟩
        exact ⟨i, a, ha, e.symm_apply_apply _⟩) with h | ⟨i, a, ha, h⟩ | ⟨j, a, ha, h⟩
    · rw [Finset.card_image_of_injective _ e.symm.injective] at h
      exact Or.inl h
    · exact Or.inr (Or.inl ⟨i, a, ha, by
        rw [hback _ h, Finset.image_insert, Finset.image_singleton]⟩)
    · exact Or.inr (Or.inr ⟨j, a, ha, by
        rw [hback _ h, Finset.image_insert, Finset.image_singleton]
        rfl⟩)
  -- an arc decreases in its last step alone
  · constructor
    · intro h hN
      have h1 := hlt (v i (a + 1)) (v i a) (by
        rw [hN, hap.finish i (by omega), hloop, hkey i a (by omega) ha]
        exact Prod.Lex.lt_iff.2 (Or.inl (show 0 < a by omega)))
      exact lt_asymm h h1
    · intro hN
      refine hlt _ _ ?_
      rw [hkey i (a + 1) (by omega) (by omega)]
      rcases Nat.eq_zero_or_pos a with rfl | h0
      · rw [hap.start i (by omega), hloop]
        exact Prod.Lex.lt_iff.2 (Or.inl one_pos)
      · rw [hkey i a h0 ha]
        exact Prod.Lex.lt_iff.2 (Or.inl (Nat.lt_succ_self a))

end TuraevViro.Surfaces

namespace ShortProofs.TuraevViroExtended

open TuraevViro.Surfaces

variable {W : BordismB (circle.sum circle) circle} {ι : W.carrier → ℂ}

/-- **Surfaces for the braiding with the arcs numbered alike**, of class `C¹`, increasing along
each arc but in its last step. -/
theorem exists_braidSurface_numberedAlike (h : IsStandardPants W ι) {κ : Type}
    {q : κ → (circle.sum (circle.sum circle).reverse).carrier} (e : κ ≃ Fin 3)
    (hq : ∀ x, q x = pantsLoops (e x) 0) :
    ∃ γ : Fin 3 → ℝ → W.bendIn.carrier,
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, braidArc i t = ι (γ i t)) ∧
      (∀ i, γ i 0 = W.bendIn.outCollar (⟨0, le_rfl⟩, pantsLoops 0 0) ∧
        γ i 1 = W.bendIn.outCollar (⟨0, le_rfl⟩, pantsLoops (![2, 1, 2] i) 0)) ∧
      ∃ N₀, ∀ N, N₀ ≤ N → ∃ hN : 2 < N, ∃ U : SurfaceTriangulation false W.bendIn q,
        U.IsChordFree ∧ U.triangulation.IsOfClass (𝓡∂ 2) 1 ∧
        ∃ (φ : Fin (3 * N) → Fin U.triangulation.numVertices)
          (v : Fin 3 → ℕ → Fin U.triangulation.numVertices),
          IsCutThrough U pantsLoops γ N φ v ∧
          (∀ i a, a < N → (v i a < v i (a + 1) ↔ a + 1 ≠ N)) ∧
          ∃ p : Fin U.triangulation.numVertices → ℂ, IsStraight U.triangulation p ∧
            (∀ x y z, x ≠ y → x ≠ z → y ≠ z → {x, y, z} ∈ U.triangulation.faces →
              (U.triangulation.IsPositiveOrdering W.bendIn.orientation ![x, y, z] ↔
                0 < area p x y z)) ∧
            IsBraidOrdered p hN φ v := by
  obtain ⟨γ, hγ, hends, N₀, hN₀⟩ := exists_braidSurface h e hq
  refine ⟨γ, hγ, hends, N₀, fun N hN => ?_⟩
  obtain ⟨hN3, U, hU, hclass, φ, v, hcut, p, hst, hP, hord⟩ := hN₀ N hN
  obtain ⟨U₁, τ, -, hfaces, hpt, hpos, hcut₁, -, hstep⟩ :=
    hcut.exists_numberedAlike (isApart_braid h hγ hends (by omega) hcut) (by omega)
  refine ⟨hN3, U₁, isChordFree_of_equiv τ hfaces hpt hU, isOfClass_of_equiv τ hfaces hpt hclass,
    τ ∘ φ, fun i a => τ (v i a), hcut₁, hstep, p ∘ τ.symm,
    hst.of_equiv τ hfaces hpt, fun x y z hxy hxz hyz hf => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := τ.surjective x
    obtain ⟨y, rfl⟩ := τ.surjective y
    obtain ⟨z, rfl⟩ := τ.surjective z
    rw [hpos, hP x y z (fun e => hxy (congrArg τ e)) (fun e => hxz (congrArg τ e))
      (fun e => hyz (congrArg τ e)) ((hfaces _).1 (by simpa [Finset.image_insert] using hf))]
    simp [area]
  · simpa [IsBraidOrdered] using hord

end ShortProofs.TuraevViroExtended
