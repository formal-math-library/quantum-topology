/-
Tests for the bistellar flips of gluings of tetrahedra.
-/
import Canon.Geometry.Hyperbolic.FigureEight
import Canon.Lemmas.Links2.GluingFlip.Moves
import Canon.Published2.GluingFlip
import Canon.Published2.GluingMoves.Sanity

/-!
# Tests for the bistellar flips of gluings of tetrahedra

The five facets of a 4-simplex are glued to each other, two different tetrahedra with a common face
form a patch, and a single tetrahedron is no patch of two facets.  A flip can be made at every patch
of one to four facets and gives one gluing up to isomorphism.  The flips are the 1–4, 2–3, 3–2 and
4–1 moves, so they keep the glued space.
-/

namespace Published2.GluingFlip.Sanity

universe u v

variable {τ : Type u} {σ : Type v} {F G : Finset (Fin 5)} {g : TetrahedralGluing τ}
  {L : TetrahedralGluing σ} {p : Patch g F} {q : Patch L G}

/-! ### Patches -/

/-- Example.  The five facets of the 4-simplex, glued along their common faces, form a gluing, the
boundary of the 4-simplex.  Each of its parts is a patch of it. -/
theorem exists_boundary : ∃ g : TetrahedralGluing (Fin 5), ∀ F : Finset (Fin 5),
    ∃ p : Patch g F, ∀ i, p.tetrahedron i = i := by
  let g₀ : TetrahedralGluing Empty := ⟨(nomatch ·.1), (nomatch ·.1), (nomatch ·.1), (nomatch ·.1),
    (nomatch ·.1), (nomatch ·.1)⟩
  let p₀ : Patch g₀ ∅ := ⟨⟨(nomatch ·.2), nofun⟩, (nomatch ·.2), nofun⟩
  let q : Facets (Fin 5) Finset.univ :=
    ⟨⟨Subtype.val, Subtype.val_injective⟩, fun i => finSuccAboveEquiv (i : Fin 5)⟩
  have hq : IsEmpty {s // s ∉ Set.range q.tetrahedron} :=
    ⟨fun s => s.2 ⟨⟨s, Finset.mem_univ _⟩, rfl⟩⟩
  obtain ⟨L, q', hq', -⟩ := p₀.exists_gluing (G := Finset.univ) isCompl_bot_top q
    (Equiv.equivOfIsEmpty _ _) 1
  obtain ⟨t, n, h⟩ := q'
  obtain rfl : t = q.tetrahedron := congrArg Facets.tetrahedron hq'
  obtain rfl : n = q.name := congrArg Facets.name hq'
  exact ⟨L, fun F => ⟨⟨⟨Subtype.val, Subtype.val_injective⟩, fun i => finSuccAboveEquiv (i : Fin 5),
    fun i j a ha => h ⟨i, Finset.mem_univ _⟩ ⟨j, Finset.mem_univ _⟩ a ha⟩, fun i => rfl⟩⟩

/-- Example.  The two tetrahedra of the figure-eight knot complement form a patch of two facets. -/
theorem nonempty_patch_figureEight : Nonempty (Patch FigureEightKnot.gluing {3, 4}) := by
  obtain ⟨p, -⟩ := exists_patch_pair (K := FigureEightKnot.gluing) (t₀ := 0) (t₁ := 1) (a := 0)
    (by decide) (by decide)
  exact ⟨p⟩

/-- Two different tetrahedra with a common face form a patch of two facets. -/
theorem exists_patch_of_partner {t₀ t₁ : τ} {a : Fin 4} (h : t₀ ≠ t₁)
    (ha : (g.partner (t₀, a)).1 = t₁) :
    ∃ p : Patch g {3, 4}, Set.range p.tetrahedron = {t₀, t₁} := by
  obtain ⟨p, h₀, h₁, -⟩ := exists_patch_pair h ha
  refine ⟨p, Set.ext fun t => ⟨?_, ?_⟩⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨i, hi⟩ := i
    rcases (by simpa using hi : i = 3 ∨ i = 4) with rfl | rfl
    exacts [.inr h₁, .inl h₀]
  · rintro (rfl | rfl)
    exacts [⟨_, h₀⟩, ⟨_, h₁⟩]

/-- A single tetrahedron is no patch of two facets, whether or not two of its faces are glued to
each other. -/
theorem isEmpty_patch [Subsingleton τ] (g : TetrahedralGluing τ) : IsEmpty (Patch g {3, 4}) :=
  ⟨fun p => absurd (p.tetrahedron.injective (Subsingleton.elim (p.tetrahedron ⟨3, by simp⟩)
    (p.tetrahedron ⟨4, by simp⟩))) (by simp)⟩

/-! ### Flips -/

/-- A face has one place after the flip, unless it lies between two tetrahedra of the patch. -/
theorem existsUnique_takesPlace_iff (h : IsCompl F G)
    {e : {t // t ∉ Set.range p.tetrahedron} ≃ {s // s ∉ Set.range q.tetrahedron}}
    {π : {t // t ∉ Set.range p.tetrahedron} → Equiv.Perm (Fin 4)} (x : τ × Fin 4) :
    (∃! z : (σ × Fin 4) × Equiv.Perm (Fin 4), TakesPlace p q e π x z.1 z.2) ↔
      ∀ i j : F, p.tetrahedron i = x.1 → (p.name i x.2 : Fin 5) ≠ j := by
  simp only [takesPlace_iff]
  constructor
  · rintro ⟨z, hz, -⟩ i j hi hj
    exact hz.not_isInner h ⟨i, j, hi, hj⟩
  · intro hx
    have hx' : ¬ p.toFacets.IsInner x := fun ⟨i, j, hi, hj⟩ => hx i j hi hj
    obtain ⟨y, φ, hy⟩ := exists_replaces (q := q.toFacets) (e := e) (π := π) h hx'
    exact ⟨(y, φ), hy, fun z hz => Prod.ext (hz.unique hy).1 (hz.unique hy).2⟩

/-- A flip can be made at every patch of one to four facets. -/
theorem exists_isFlip (p : Patch g F) (hF : F.Nonempty) (hF' : F ≠ Finset.univ) :
    ∃ (L : TetrahedralGluing ({t // t ∉ Set.range p.tetrahedron} ⊕ {i // i ∈ Fᶜ})) (q : Patch L Fᶜ),
      IsFlip p q := by
  let f : {i // i ∈ Fᶜ} ↪ {t // t ∉ Set.range p.tetrahedron} ⊕ {i // i ∈ Fᶜ} :=
    ⟨.inr, Sum.inr_injective⟩
  obtain ⟨L, q, -, h, -⟩ := p.exists_isFlip hF (by rwa [← Finset.compl_ne_univ_iff_nonempty,
    compl_compl]) isCompl_compl ⟨f, fun i => finSuccAboveEquiv (i : Fin 5)⟩
    (Equiv.ofBijective _ (bijective_outside f rfl)) 1
  exact ⟨L, q, h⟩

/-- The gluing after a flip is determined up to isomorphism. -/
theorem isIso_of_isFlip {σ' : Type*} {L' : TetrahedralGluing σ'} {q' : Patch L' G} (h : IsFlip p q)
    (h' : IsFlip p q') : L.IsIso L' :=
  h.isIso h'

/-- The flip back is a flip. -/
theorem isFlip_comm : IsFlip p q ↔ IsFlip q p :=
  ⟨IsFlip.symm, IsFlip.symm⟩

/-- A patch is not replaced by itself. -/
theorem not_isFlip_self (p : Patch g F) : ¬ IsFlip p p := fun h =>
  h.1.ne_empty (disjoint_self.1 h.2.2.1.disjoint)

/-- The tetrahedra of a patch and the others. -/
private theorem card_eq [Finite τ] (f : F ↪ τ) :
    Nat.card τ = F.card + Nat.card {t // t ∉ Set.range f} := by
  classical
  rw [← Nat.card_congr (Equiv.sumCompl (· ∈ Set.range f)), Nat.card_sum,
    ← Nat.card_congr (Equiv.ofInjective f f.injective), Nat.card_eq_fintype_card, Fintype.card_coe]

/-- A flip exchanges `k` tetrahedra for `5 - k`. -/
theorem card_of_isFlip [Finite τ] [Finite σ] (h : IsFlip p q) :
    Nat.card σ + F.card = Nat.card τ + (5 - F.card) := by
  obtain ⟨-, -, hFG, e, -⟩ := h
  have h : G.card = 5 - F.card := by rw [← hFG.compl_eq, Finset.card_compl, Fintype.card_fin]
  rw [card_eq p.tetrahedron, card_eq q.tetrahedron, Nat.card_congr e]
  omega

/-- The flips are the four bistellar moves. -/
theorem isBistellarMove_iff {τ σ : Type u} {K : TetrahedralGluing τ} {L : TetrahedralGluing σ} :
    GluingMoves.IsBistellarMove K L ↔
      ∃ (F G : Finset (Fin 5)) (p : Patch K F) (q : Patch L G), IsFlip p q :=
  GluingFlip.isBistellarMove_iff

/-- A flip of one tetrahedron is a 1–4 move. -/
theorem isOneFourMove_of_isFlip {τ σ : Type u} {K : TetrahedralGluing τ} {L : TetrahedralGluing σ}
    {p : Patch K F} {q : Patch L G} (h : IsFlip p q) (hF : F.card = 1) :
    GluingMoves.IsOneFourMove K L :=
  GluingFlip.isOneFourMove_of_isFlip h hF

/-- A flip of two tetrahedra is a 2–3 move. -/
theorem isTwoThreeMove_of_isFlip {τ σ : Type u} {K : TetrahedralGluing τ} {L : TetrahedralGluing σ}
    {p : Patch K F} {q : Patch L G} (h : IsFlip p q) (hF : F.card = 2) : K.IsTwoThreeMove L :=
  GluingFlip.isTwoThreeMove_of_isFlip h hF

/-- A flip keeps the glued space. -/
theorem nonempty_homeomorph_of_isFlip {τ σ : Type u} {K : TetrahedralGluing τ}
    {L : TetrahedralGluing σ} {p : Patch K F} {q : Patch L G} (h : IsFlip p q) :
    Nonempty (K.space ≃ₜ L.space) :=
  GluingMoves.Sanity.nonempty_homeomorph_of_isBistellarMove
    (GluingFlip.isBistellarMove_iff.2 ⟨F, G, p, q, h⟩)

end Published2.GluingFlip.Sanity
