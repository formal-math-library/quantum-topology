import Canon.QuantumTrace.HiattChange
import Canon.Lemmas.Skein.HiattFlip
import Canon.Lemmas.Surface.IdealTriangulation
import Canon.Lemmas.Surface.IdealRealization.Connected
import Canon.Lemmas.Topology.Isotopy
import Canon.Surface.IdealTriangulation.Witnesses.Square
import Canon.Surface.IdealTriangulation.Moves.Sanity
import Canon.Skein.ChekhovFock.HiattFlip.Sanity

/-!
# Tests for Hiatt's coordinate changes between ideal triangulations

`Skein.IsHiattChange` is tested on arbitrary ideal triangulations: the identity is the coordinate
change from a triangulation to itself, a diagonal exchange and a re-indexing each have a
coordinate change, with the values of the sources, and coordinate changes compose; two
successive exchanges of the same diagonal give the coordinate change of a re-indexing.
Coordinate changes are local: they never mix the edges of different components of the surface.
Hence an isomorphism with the values of a diagonal exchange, between triangulations of two
disjoint squares of which the second is not the exchange of the first but has its side labels,
is not a coordinate change; and neither is the isomorphism that exchanges the labels of the
two squares, which no isotopy realises.  For triangulations with a single face, where
no diagonal exchange is possible, every coordinate change is a re-indexing which keeps the
cyclic order of the sides; hence the automorphism that inverts every generator is not one.  A
real example is the unit square without its corners, cut by one diagonal and by the other:
there the coordinate change is computed on three monomials.
-/

namespace Skein.HiattChangeSanity

open QuantumTorus

section

variable {S : Type*} [TopologicalSpace S] {F E : Type*} [Fintype F] [DecidableEq F]
  [DecidableEq E] {R : Type*} [CommRing R] [IsDomain R]

/-! ### Examples -/

/-- The identity is the coordinate change from an ideal triangulation to itself. -/
theorem isHiattChange_refl (ω : Rˣ) (T : Surface.IdealTriangulation S F E) :
    IsHiattChange ω T T AlgEquiv.refl :=
  IsHiattChange.reindex T T (Equiv.refl E) (Equiv.refl F) (fun _ => 0) AlgEquiv.refl
    ⟨Homeomorph.refl S, Homeomorph.IsotopicB.refl _, fun e => by simp⟩
    (fun f k => by rw [add_zero]; rfl) fun _ _ _ hx => hx

/-- A diagonal exchange in the square of two different faces has a coordinate change, when
there are finitely many edges: the isomorphism singled out by `ChekhovFock.IsHiattFlip`. -/
theorem exists_isHiattChange_of_isDiagonalExchange [Finite E] (ω : Rˣ)
    (T T' : Surface.IdealTriangulation S F E) (f₁ : F) (k₁ : Fin 3) (f₂ : F) (k₂ : Fin 3)
    (h : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂) (hne : f₁ ≠ f₂) :
    ∃ θ : ChekhovFock.balancedFraction ω T'.side ≃ₐ[R] ChekhovFock.balancedFraction ω T.side,
      ChekhovFock.IsHiattFlip ω T.side T'.side f₁ k₁ f₂ k₂ θ ∧ IsHiattChange ω T T' θ := by
  have hi : ∀ f k, T.side f k = T.side f₁ k₁ → (f = f₁ ∧ k = k₁) ∨ (f = f₂ ∧ k = k₂) := by
    intro f k hfk
    rcases T.side_le_two (f, k) (f₁, k₁) (f₂, k₂) hfk h.2.1 with h1 | h1 | h1
    · exact Or.inl ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
    · exact absurd (congrArg Prod.fst h1) hne
    · exact Or.inr ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : ChekhovFock.balancedFraction ω T'.side ≃ₐ[R]
      ChekhovFock.balancedFraction ω T.side,
      ChekhovFock.IsHiattFlip ω T.side T'.side f₁ k₁ f₂ k₂ θ := by
    rw [h.2.2.1]
    exact ⟨_, HiattFlipSanity.isHiattFlip_hiattFlipEquiv ω T.side f₁ k₁ f₂ k₂ hne h.2.1 hi⟩
  exact ⟨θ, hθ, IsHiattChange.exchange T T' f₁ k₁ f₂ k₂ θ h hθ⟩

/-- Coordinate changes compose: one from `T'` to `T` after one from `T''` to `T'` is one from
`T''` to `T`. -/
theorem isHiattChange_trans (ω : Rˣ) (T T' T'' : Surface.IdealTriangulation S F E)
    (θ : ChekhovFock.balancedFraction ω T'.side ≃ₐ[R] ChekhovFock.balancedFraction ω T.side)
    (θ' : ChekhovFock.balancedFraction ω T''.side ≃ₐ[R] ChekhovFock.balancedFraction ω T'.side)
    (h : IsHiattChange ω T T' θ) (h' : IsHiattChange ω T' T'' θ') :
    IsHiattChange ω T T'' (θ'.trans θ) :=
  IsHiattChange.trans T T' T'' θ θ' h h'

/-- **The Reflexivity Relation.** If `T'` is a diagonal exchange of `T` and `T''` is the
diagonal exchange of `T'` in the same square, so that `T''` is `T` again up to isotopy with the
two faces exchanged, then the coordinate changes of the two exchanges compose to a coordinate
change from `T` to `T''` which sends the monomial of `T''` with a balanced exponent `k` to the
monomial of `T` with the same exponent, as the re-indexing with the identity of the labels
does. -/
theorem isHiattChange_exchange_exchange (ω : Rˣ) (T T' T'' : Surface.IdealTriangulation S F E)
    (f₁ : F) (k₁ : Fin 3) (f₂ : F) (k₂ : Fin 3)
    (θ : ChekhovFock.balancedFraction ω T'.side ≃ₐ[R] ChekhovFock.balancedFraction ω T.side)
    (θ' : ChekhovFock.balancedFraction ω T''.side ≃ₐ[R] ChekhovFock.balancedFraction ω T'.side)
    (hex : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂) (hex' : T'.IsDiagonalExchange T'' f₁ k₁ f₂ k₂)
    (hθ : ChekhovFock.IsHiattFlip ω T.side T'.side f₁ k₁ f₂ k₂ θ)
    (hθ' : ChekhovFock.IsHiattFlip ω T'.side T''.side f₁ k₁ f₂ k₂ θ') :
    IsHiattChange ω T T'' (θ'.trans θ) ∧
      ∀ k ∈ Surface.balancedExponents T''.side,
        ∀ x : ChekhovFock.balancedFraction ω T''.side,
          (x : QuantumTorus.FractionField R ω (Surface.edgeForm T''.side)) =
              toFractionField ω (Surface.edgeForm T''.side)
                (ChekhovFock.monomial ω T''.side k) →
            ((θ'.trans θ) x : QuantumTorus.FractionField R ω (Surface.edgeForm T.side)) =
              toFractionField ω (Surface.edgeForm T.side) (ChekhovFock.monomial ω T.side k) := by
  have hi : ∀ f k, T.side f k = T.side f₁ k₁ → (f = f₁ ∧ k = k₁) ∨ (f = f₂ ∧ k = k₂) := by
    intro f k hfk
    rcases T.side_le_two (f, k) (f₁, k₁) (f₂, k₂) hfk hex.2.1 with h1 | h1 | h1
    · exact Or.inl ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
    · exact absurd (congrArg Prod.fst h1) hθ.1
    · exact Or.inr ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
  exact ⟨IsHiattChange.trans T T' T'' θ θ' (IsHiattChange.exchange T T' f₁ k₁ f₂ k₂ θ hex hθ)
      (IsHiattChange.exchange T' T'' f₁ k₁ f₂ k₂ θ' hex' hθ'),
    fun k hk x hx => ChekhovFock.coe_flip_flip_monomial ω T.side T'.side T''.side f₁ k₁ f₂ k₂
      hθ.1 hθ.2.1 hi hθ.2.2.1 hθ'.2.2.1 θ θ' (HiattFlipSanity.apply_eq_of_isHiattFlip hθ)
      (HiattFlipSanity.apply_eq_of_isHiattFlip hθ') k hk x hx⟩

/-- A re-indexing has a coordinate change, when there are finitely many edges: if an isotopy
carries every edge `e` of `T` onto the edge `σ e` of `T'` and the face `τ f` of `T'` has for
sides, counted from its side number `r f`, the edges corresponding through `σ` to the sides of
the face `f` of `T`, there is a coordinate change which sends the monomial of `T'` with a
balanced exponent `k` to the monomial of `T` with exponent `k ∘ σ`. -/
theorem exists_isHiattChange_of_isIsotopic [Finite E] (ω : Rˣ)
    (T T' : Surface.IdealTriangulation S F E) (σ : E ≃ E) (τ : F ≃ F) (r : F → Fin 3)
    (h : T.IsIsotopic T' σ) (hside : ∀ f k, T'.side (τ f) (k + r f) = σ (T.side f k)) :
    ∃ θ : ChekhovFock.balancedFraction ω T'.side ≃ₐ[R] ChekhovFock.balancedFraction ω T.side,
      IsHiattChange ω T T' θ ∧
        ∀ k ∈ Surface.balancedExponents T'.side,
          ∀ x : ChekhovFock.balancedFraction ω T'.side,
            (x : QuantumTorus.FractionField R ω (Surface.edgeForm T'.side)) =
                toFractionField ω (Surface.edgeForm T'.side)
                  (ChekhovFock.monomial ω T'.side k) →
              (θ x : QuantumTorus.FractionField R ω (Surface.edgeForm T.side)) =
                toFractionField ω (Surface.edgeForm T.side)
                  (ChekhovFock.monomial ω T.side (k ∘ σ)) :=
  ⟨ChekhovFock.reindexEquiv T.side T'.side σ τ r hside ω,
    IsHiattChange.reindex T T' σ τ r _ h hside
      (ChekhovFock.coe_reindexEquiv T.side T'.side σ τ r hside ω),
    ChekhovFock.coe_reindexEquiv T.side T'.side σ τ r hside ω⟩

/-- The coordinate change of a re-indexing on the squares of the generators, as in the sources:
the square of the generator of the edge `σ e` of `T'` goes to the square of the generator of the
edge `e` of `T`, which is the same edge of the surface up to isotopy. -/
theorem exists_isHiattChange_sq_gen [Finite E] (ω : Rˣ)
    (T T' : Surface.IdealTriangulation S F E) (σ : E ≃ E) (τ : F ≃ F) (r : F → Fin 3)
    (h : T.IsIsotopic T' σ) (hside : ∀ f k, T'.side (τ f) (k + r f) = σ (T.side f k)) :
    ∃ θ : ChekhovFock.balancedFraction ω T'.side ≃ₐ[R] ChekhovFock.balancedFraction ω T.side,
      IsHiattChange ω T T' θ ∧
        ∀ (e : E) (x : ChekhovFock.balancedFraction ω T'.side),
          (x : QuantumTorus.FractionField R ω (Surface.edgeForm T'.side)) =
              toFractionField ω (Surface.edgeForm T'.side)
                (ChekhovFock.monomial ω T'.side (2 • Pi.single (σ e) 1)) →
            (θ x : QuantumTorus.FractionField R ω (Surface.edgeForm T.side)) =
              toFractionField ω (Surface.edgeForm T.side)
                (ChekhovFock.monomial ω T.side (2 • Pi.single e 1)) := by
  obtain ⟨θ, hθ, hv⟩ := exists_isHiattChange_of_isIsotopic ω T T' σ τ r h hside
  refine ⟨θ, hθ, fun e x hx => ?_⟩
  have h1 := hv _ (Surface.two_nsmul_mem_balancedExponents _ _) x hx
  have h2 : (2 • Pi.single (σ e) 1 : E → ℤ) ∘ σ = 2 • Pi.single e 1 := by
    funext e'
    rw [Function.comp_apply, Pi.smul_apply, Pi.smul_apply, Pi.single_apply, Pi.single_apply]
    simp only [σ.injective.eq_iff]
  rw [h2] at h1
  exact h1

/-! ### Locality -/

/-- **Coordinate changes are local.** Let `U` be a subset of the surface that is open and
closed, a union of components.  If an element of the square root fraction algebra of `T'`
commutes with the squares of the generators of all edges of `T'` lying in `U`, then its image
under a coordinate change from `T'` to `T` commutes with the squares of the generators of all
edges of `T` lying in `U`: a coordinate change never mixes the edges of different components of
the surface. -/
theorem commute_of_isHiattChange_of_isClopen (ω : Rˣ) (T T' : Surface.IdealTriangulation S F E)
    (θ : ChekhovFock.balancedFraction ω T'.side ≃ₐ[R] ChekhovFock.balancedFraction ω T.side)
    (h : IsHiattChange ω T T' θ) (U : Set S) (hU : IsClopen U)
    (x : ChekhovFock.balancedFraction ω T'.side)
    (hx : ∀ e, T'.edgeSet e ⊆ U →
      Commute (x : QuantumTorus.FractionField R ω (Surface.edgeForm T'.side))
        (toFractionField ω (Surface.edgeForm T'.side)
          (ChekhovFock.monomial ω T'.side (2 • Pi.single e 1))))
    (e : E) (he : T.edgeSet e ⊆ U) :
    Commute (θ x : QuantumTorus.FractionField R ω (Surface.edgeForm T.side))
      (toFractionField ω (Surface.edgeForm T.side)
        (ChekhovFock.monomial ω T.side (2 • Pi.single e 1))) := by
  induction h generalizing e with
  | exchange T T' f₁ k₁ f₂ k₂ θ hex hflip =>
    have hne : f₁ ≠ f₂ := hflip.1
    obtain ⟨-, hs, -, hother, -, hgeo⟩ := hex
    obtain ⟨hsub, hc₁, -⟩ := hgeo hne
    have hi : ∀ f k, T.side f k = T.side f₁ k₁ → (f = f₁ ∧ k = k₁) ∨ (f = f₂ ∧ k = k₂) := by
      intro f k hfk
      rcases T.side_le_two (f, k) (f₁, k₁) (f₂, k₂) hfk hs with h1 | h1 | h1
      · exact Or.inl ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
      · exact absurd (congrArg Prod.fst h1) hne
      · exact Or.inr ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
    -- a face lies in `U` or in its complement
    have hface : ∀ (f : F) (s : S), s ∈ T.faceSet f → (s ∈ U → T.faceSet f ⊆ U) ∧
        (s ∉ U → T.faceSet f ⊆ Uᶜ) := by
      intro f s hs
      have hpre : IsPreconnected (T.faceSet f) := isPreconnected_range (T.continuous_faceMap f)
      exact ⟨fun h => hpre.subset_isClopen hU ⟨s, hs, h⟩,
        fun h => hpre.subset_isClopen hU.compl ⟨s, hs, h⟩⟩
    -- the midpoint of the side `k` of the face `f`
    have hmid : ∀ (f : F) (k : Fin 3), ∃ s, s ∈ T.faceSet f ∧ s ∈ T.edgeSet (T.side f k) ∧
        T.IsSidePoint f k (1 / 2) s := fun f k =>
      ⟨_, ⟨_, rfl⟩, T.faceMap_mem_edgeSet (Surface.sideAt_add_two k (1 / 2)),
        T.isSidePoint_faceMap_sideAt f k (by norm_num) (by norm_num)⟩
    obtain ⟨s, hs₁, hsi, hsp⟩ := hmid f₁ k₁
    have hs₂ : s ∈ T.faceSet f₂ := by
      obtain ⟨y, -, -, hy⟩ := hsp.opposite (fun h => hne (congrArg Prod.fst h)) hs
      exact ⟨y, hy⟩
    have hnew : (T'.edgeSet (T.side f₁ k₁)).Nonempty := T'.edgeSet_nonempty _
    have hL : T.side f₁ k₁ ∈ {e | T'.edgeSet e ⊆ U} ∨ ∀ e ∈ {e | T'.edgeSet e ⊆ U},
        e ≠ T.side f₁ k₁ ∧ e ≠ T.side f₁ (k₁ + 1) ∧ e ≠ T.side f₁ (k₁ + 2) ∧
          e ≠ T.side f₂ (k₂ + 1) ∧ e ≠ T.side f₂ (k₂ + 2) := by
      by_cases hsU : s ∈ U
      · refine Or.inl fun p hp => ?_
        rcases hsub hp with hp | hp
        · exact (hface f₁ s hs₁).1 hsU hp
        · exact (hface f₂ s hs₂).1 hsU hp
      · refine Or.inr fun e' he' => ?_
        have h0 : e' ≠ T.side f₁ k₁ := by
          rintro rfl
          obtain ⟨p, hp⟩ := hnew
          rcases hsub hp with hp' | hp'
          · exact (hface f₁ s hs₁).2 hsU hp' (he' hp)
          · exact (hface f₂ s hs₂).2 hsU hp' (he' hp)
        have hmem : T.edgeSet e' ⊆ U := by
          rw [← hother e' h0]
          exact he'
        have hside : ∀ (f : F), T.faceSet f ⊆ Uᶜ → ∀ k, e' ≠ T.side f k := by
          rintro f hf k rfl
          obtain ⟨p, hp, hpe, -⟩ := hmid f k
          exact hf hp (hmem hpe)
        exact ⟨h0, hside f₁ ((hface f₁ s hs₁).2 hsU) _, hside f₁ ((hface f₁ s hs₁).2 hsU) _,
          hside f₂ ((hface f₂ s hs₂).2 hsU) _, hside f₂ ((hface f₂ s hs₂).2 hsU) _⟩
    have heL : e ∈ {e | T'.edgeSet e ⊆ U} := by
      by_cases h0 : e = T.side f₁ k₁
      · rcases hL with h | h
        · rw [h0]
          exact h
        · subst h0
          have hsU : s ∈ U := he hsi
          intro p hp
          rcases hsub hp with hp | hp
          · exact (hface f₁ s hs₁).1 hsU hp
          · exact (hface f₂ s hs₂).1 hsU hp
      · change T'.edgeSet e ⊆ U
        rw [hother e h0]
        exact he
    exact ChekhovFock.commute_flip_sq_gen ω T.side T'.side f₁ k₁ f₂ k₂ hne hi θ
      (HiattFlipSanity.apply_eq_of_isHiattFlip hflip) {e | T'.edgeSet e ⊆ U} hL x
      (fun e he => hx e he) e heL
  | reindex T T' σ τ r θ hiso hside hval =>
    obtain ⟨g, hg, hedge⟩ := hiso
    obtain ⟨G, h0, h1, -⟩ := Homeomorph.isotopic_iff.1 hg
    -- the isotopy moves no point out of `U`
    have hgU : ∀ s ∈ U, g s ∈ U := by
      intro s hs
      have hcl : IsClopen ((fun t : unitInterval => G (t, s)) ⁻¹' U) :=
        hU.preimage (by fun_prop)
      have huniv := hcl.eq_univ ⟨0, by
        change G (0, s) ∈ U
        rw [h0]
        exact hs⟩
      have hmem : (1 : unitInterval) ∈ (fun t : unitInterval => G (t, s)) ⁻¹' U := by
        rw [huniv]
        exact Set.mem_univ _
      change G (1, s) ∈ U at hmem
      rwa [h1] at hmem
    have hσe : T'.edgeSet (σ e) ⊆ U := by
      rw [← hedge e]
      rintro _ ⟨s, hs, rfl⟩
      exact hgU s (he hs)
    have hk : (2 • Pi.single (σ e) 1 : E → ℤ) ∈ Surface.balancedExponents T'.side :=
      Surface.two_nsmul_mem_balancedExponents _ _
    have hmem := ChekhovFock.toFractionField_mem_balancedFraction ω T'.side
      (ChekhovFock.monomial_mem_balanced (R := R) ω T'.side hk)
    have h2 : Commute x ⟨_, hmem⟩ := Subtype.ext (hx (σ e) hσe)
    have h3 : Commute (θ x : QuantumTorus.FractionField R ω (Surface.edgeForm T.side))
        (θ ⟨_, hmem⟩ : ChekhovFock.balancedFraction ω T.side) :=
      congrArg Subtype.val (h2.map θ)
    have h4 : (2 • Pi.single (σ e) 1 : E → ℤ) ∘ σ = 2 • Pi.single e 1 := by
      funext e'
      rw [Function.comp_apply, Pi.smul_apply, Pi.smul_apply, Pi.single_apply, Pi.single_apply]
      simp only [σ.injective.eq_iff]
    rwa [hval _ hk ⟨_, hmem⟩ rfl, h4] at h3
  | trans T T' T'' θ θ' _ _ ih ih' =>
    exact ih (θ' x) (fun e' he' => ih' x hx e' he') e he

/-! ### Triangulations with a single face -/

/-- Between ideal triangulations with a single face, where no diagonal exchange is possible,
every coordinate change is a re-indexing: some isotopy carries every edge `e` of `T` onto the
edge `σ e` of `T'`, the sides of the face of `T'`, counted from some side, are the edges
corresponding through `σ` to the sides of the face of `T`, and the monomial of `T'` with a
balanced exponent `k` goes to the monomial of `T` with exponent `k ∘ σ`. -/
theorem exists_equiv_of_isHiattChange [Subsingleton F] (ω : Rˣ)
    (T T' : Surface.IdealTriangulation S F E)
    (θ : ChekhovFock.balancedFraction ω T'.side ≃ₐ[R] ChekhovFock.balancedFraction ω T.side)
    (h : IsHiattChange ω T T' θ) :
    ∃ (σ : E ≃ E) (r : F → Fin 3), T.IsIsotopic T' σ ∧
      (∀ f k, T'.side f (k + r f) = σ (T.side f k)) ∧
      ∀ k ∈ Surface.balancedExponents T'.side,
        ∀ x : ChekhovFock.balancedFraction ω T'.side,
          (x : QuantumTorus.FractionField R ω (Surface.edgeForm T'.side)) =
              toFractionField ω (Surface.edgeForm T'.side)
                (ChekhovFock.monomial ω T'.side k) →
            (θ x : QuantumTorus.FractionField R ω (Surface.edgeForm T.side)) =
              toFractionField ω (Surface.edgeForm T.side)
                (ChekhovFock.monomial ω T.side (k ∘ σ)) := by
  induction h with
  | exchange T T' f₁ k₁ f₂ k₂ θ _ hflip => exact absurd (Subsingleton.elim f₁ f₂) hflip.1
  | reindex T T' σ τ r θ hiso hside hval =>
    refine ⟨σ, r, hiso, fun f k => ?_, hval⟩
    rw [← hside f k, Subsingleton.elim (τ f) f]
  | trans T T' T'' θ θ' _ _ ih ih' =>
    obtain ⟨σ, r, ⟨g, hg, he⟩, hs, hv⟩ := ih
    obtain ⟨σ', r', ⟨g', hg', he'⟩, hs', hv'⟩ := ih'
    refine ⟨σ.trans σ', fun f => r f + r' f,
      ⟨g.trans g', hg.trans_homeomorph hg', fun e => ?_⟩, fun f k => ?_, fun k hk x hx => ?_⟩
    · rw [Equiv.trans_apply, ← he', ← he, Set.image_image]
      rfl
    · rw [← add_assoc, hs', hs]
      rfl
    · have h1 := hv' k hk x hx
      have h2 : k ∘ σ' ∈ Surface.balancedExponents T'.side := by
        have h3 := (θ' x).2
        rw [h1, ChekhovFock.toFractionField_mem_balancedFraction_iff,
          ChekhovFock.monomial_mem_balanced_iff] at h3
        exact h3
      exact hv (k ∘ σ') h2 (θ' x) h1

/-- For an ideal triangulation with a single face, an automorphism of the square root fraction
algebra that sends every balanced monomial to the monomial with the opposite exponent, so that
it inverts every generator, is not a coordinate change from the triangulation to itself. -/
theorem not_isHiattChange_of_neg [Subsingleton F] (ω : Rˣ)
    (T : Surface.IdealTriangulation S F E)
    (θ : ChekhovFock.balancedFraction ω T.side ≃ₐ[R] ChekhovFock.balancedFraction ω T.side)
    (hθ : ∀ k ∈ Surface.balancedExponents T.side,
      ∀ x : ChekhovFock.balancedFraction ω T.side,
        (x : QuantumTorus.FractionField R ω (Surface.edgeForm T.side)) =
            toFractionField ω (Surface.edgeForm T.side) (ChekhovFock.monomial ω T.side k) →
          (θ x : QuantumTorus.FractionField R ω (Surface.edgeForm T.side)) =
            toFractionField ω (Surface.edgeForm T.side) (ChekhovFock.monomial ω T.side (-k)))
    (e : E) : ¬ IsHiattChange ω T T θ := by
  intro h
  obtain ⟨σ, -, -, -, hv⟩ := exists_equiv_of_isHiattChange ω T T θ h
  have hk : (2 • Pi.single e 1 : E → ℤ) ∈ Surface.balancedExponents T.side :=
    Surface.two_nsmul_mem_balancedExponents _ _
  have hmem := ChekhovFock.toFractionField_mem_balancedFraction ω T.side
    (ChekhovFock.monomial_mem_balanced (R := R) ω T.side hk)
  have h1 := (hθ _ hk ⟨_, hmem⟩ rfl).symm.trans (hv _ hk ⟨_, hmem⟩ rfl)
  have h2 := congrFun (ChekhovFock.monomial_injective ω T.side (toFractionField_injective h1))
    (σ.symm e)
  have h3 : (-(2 • Pi.single e 1 : E → ℤ)) (σ.symm e) =
      -(2 * (Pi.single e 1 : E → ℤ) (σ.symm e)) := by
    rw [Pi.neg_apply, Pi.smul_apply, two_nsmul, two_mul]
  have h4 : ((2 • Pi.single e 1 : E → ℤ) ∘ σ) (σ.symm e) = 2 := by
    rw [Function.comp_apply, Equiv.apply_symm_apply, Pi.smul_apply, Pi.single_eq_same]
    rfl
  have h5 : (Pi.single e 1 : E → ℤ) (σ.symm e) = 0 ∨ (Pi.single e 1 : E → ℤ) (σ.symm e) = 1 := by
    rw [Pi.single_apply]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  rw [h3, h4] at h2
  omega

/-- For an ideal triangulation with a single face and finitely many edges, the automorphism of
the square root fraction algebra that inverts every generator exists and is not a coordinate
change from the triangulation to itself. -/
theorem exists_algEquiv_not_isHiattChange [Subsingleton F] [Finite E] (ω : Rˣ)
    (T : Surface.IdealTriangulation S F E) (e : E) :
    ∃ θ : ChekhovFock.balancedFraction ω T.side ≃ₐ[R] ChekhovFock.balancedFraction ω T.side,
      (∀ k ∈ Surface.balancedExponents T.side,
        ∀ x : ChekhovFock.balancedFraction ω T.side,
          (x : QuantumTorus.FractionField R ω (Surface.edgeForm T.side)) =
              toFractionField ω (Surface.edgeForm T.side) (ChekhovFock.monomial ω T.side k) →
            (θ x : QuantumTorus.FractionField R ω (Surface.edgeForm T.side)) =
              toFractionField ω (Surface.edgeForm T.side)
                (ChekhovFock.monomial ω T.side (-k))) ∧
        ¬ IsHiattChange ω T T θ :=
  ⟨ChekhovFock.inversionEquiv ω T.side, ChekhovFock.coe_inversionEquiv ω T.side,
    not_isHiattChange_of_neg ω T _ (ChekhovFock.coe_inversionEquiv ω T.side) e⟩

end

/-! ### Triangulations in the wrong place -/

section Components

open Surface.IdealTriangulation

variable {R : Type*} [CommRing R] [IsDomain R]

/-- The side labels of a diagonal exchange do not make a coordinate change: the new
triangulation has to be the exchange in the surface.  In the disjoint union of two squares, each
cut along a diagonal, let `T'` have the side labels of the diagonal exchange at the diagonal `0`
of the first square, with its faces `0, 1` placed in the second square and its faces `2, 3` in
the first one.  When `ω ^ 8 ≠ 1`, an isomorphism with the values of Hiatt's coordinate change
for these side labels is not a coordinate change from the two squares to `T'`. -/
theorem not_isHiattChange_twoSquares_swap (ω : Rˣ) (hω : ω ^ 8 ≠ 1)
    (θ : ChekhovFock.balancedFraction ω twoSquaresSwap.side ≃ₐ[R]
      ChekhovFock.balancedFraction ω twoSquares.side)
    (hθ : ChekhovFock.IsHiattFlip ω twoSquares.side twoSquaresSwap.side 0 2 1 0 θ) :
    ¬ IsHiattChange ω twoSquares twoSquaresSwap θ := by
  intro h
  have hU : IsClopen (twoSquaresIndex ⁻¹' {0}) :=
    (isClopen_discrete {0}).preimage continuous_twoSquaresIndex
  have hk : (2 • Pi.single 0 1 : Fin 10 → ℤ) ∈ Surface.balancedExponents twoSquaresSwap.side :=
    Surface.two_nsmul_mem_balancedExponents _ _
  have hmem := ChekhovFock.toFractionField_mem_balancedFraction ω twoSquaresSwap.side
    (ChekhovFock.monomial_mem_balanced (R := R) ω twoSquaresSwap.side hk)
  have hc := commute_of_isHiattChange_of_isClopen ω twoSquares twoSquaresSwap θ h _ hU
    ⟨_, hmem⟩ (fun e he => ?_) 1 ?_
  · -- the image of the square of the generator of the new diagonal
    have hv := HiattFlipSanity.apply_eq_of_isHiattFlip hθ _ hk ⟨_, hmem⟩ rfl
    have e1 : ((2 • Pi.single 0 1 : Fin 10 → ℤ) (twoSquares.side 0 (2 + 1)) -
        (2 • Pi.single 0 1 : Fin 10 → ℤ) (twoSquares.side 0 (2 + 2)) +
        (2 • Pi.single 0 1 : Fin 10 → ℤ) (twoSquares.side 1 (0 + 1)) -
        (2 • Pi.single 0 1 : Fin 10 → ℤ) (twoSquares.side 1 (0 + 2))) / 2 = 0 := by
      decide
    have e2 : Function.update (2 • Pi.single 0 1 : Fin 10 → ℤ) (twoSquares.side 0 2)
        ((2 • Pi.single 0 1 : Fin 10 → ℤ) (twoSquares.side 0 (2 + 2)) +
          (2 • Pi.single 0 1 : Fin 10 → ℤ) (twoSquares.side 1 (0 + 2)) -
          (2 • Pi.single 0 1 : Fin 10 → ℤ) (twoSquares.side 0 2)) =
        -(2 • Pi.single 0 1 : Fin 10 → ℤ) := by
      decide
    rw [e1, e2, dilogRatio_zero, one_mul] at hv
    rw [hv] at hc
    have h1 := ChekhovFock.zpow_two_mul_edgeForm_eq_one_of_commute ω twoSquares.side hc
    have h2 : 2 * Surface.edgeForm twoSquares.side (-(2 • Pi.single 0 1 : Fin 10 → ℤ))
        (2 • Pi.single 1 1) = 8 := by
      decide
    rw [h2] at h1
    exact hω (by exact_mod_cast h1)
  · -- an edge of `T'` in the first square is an edge of its faces `2, 3`
    obtain ⟨f, k, rfl⟩ := twoSquaresSwap.side_surjective e
    have hp : twoSquaresSwap.faceMap f ⟨Surface.sideAt k (1 / 2),
        Surface.sideAt_mem k (by norm_num) (by norm_num)⟩ ∈
        twoSquaresSwap.edgeSet (twoSquaresSwap.side f k) :=
      twoSquaresSwap.faceMap_mem_edgeSet (Surface.sideAt_add_two k (1 / 2))
    have hf : (![0, 0, 1, 1] : Fin 4 → Fin 2) (twoSquaresSwapFace f) = 0 := he hp
    have h0 : ∀ (f : Fin 4) (k : Fin 3),
        (![0, 0, 1, 1] : Fin 4 → Fin 2) (twoSquaresSwapFace f) = 0 →
        Surface.edgeForm twoSquaresSwap.side (2 • Pi.single 0 1 : Fin 10 → ℤ)
          (2 • Pi.single (twoSquaresSwap.side f k) 1) = 0 := by
      decide
    exact ChekhovFock.commute_toFractionField_monomial_of_edgeForm_eq_zero ω _ (h0 f k hf)
  · -- the edge `1` of the two squares lies in the first square
    rintro _ ⟨f, k, x, hs, -, rfl⟩
    have h0 : ∀ (f : Fin 4) (k : Fin 3), twoSquares.side f k = 1 →
        (![0, 0, 1, 1] : Fin 4 → Fin 2) f = 0 := by
      decide
    exact h0 f k hs

/-- The isomorphism of the previous test exists.  The triangulation `T'` of the two squares has
the side labels of the diagonal exchange of the two squares at the edge `0`, and its faces are
the faces of the two squares with the two squares exchanged; there is an isomorphism with the
values of Hiatt's coordinate change for these side labels, and when `ω ^ 8 ≠ 1` it is not a
coordinate change from the two squares to `T'`. -/
theorem exists_isHiattFlip_not_isHiattChange_twoSquares (ω : Rˣ) (hω : ω ^ 8 ≠ 1) :
    twoSquaresSwap.side = Surface.flipSide twoSquares.side 0 2 1 0 ∧
      (∀ f x, twoSquaresSwap.faceMap f x = twoSquares.faceMap (twoSquaresSwapFace f) x) ∧
      twoSquaresSwapFace 0 = 2 ∧ twoSquaresSwapFace 1 = 3 ∧
      ∃ θ : ChekhovFock.balancedFraction ω twoSquaresSwap.side ≃ₐ[R]
          ChekhovFock.balancedFraction ω twoSquares.side,
        ChekhovFock.IsHiattFlip ω twoSquares.side twoSquaresSwap.side 0 2 1 0 θ ∧
          ¬ IsHiattChange ω twoSquares twoSquaresSwap θ := by
  have hi : ∀ (f : Fin 4) (k : Fin 3), twoSquares.side f k = twoSquares.side 0 2 →
      (f = 0 ∧ k = 2) ∨ (f = 1 ∧ k = 0) := by
    decide
  have hflip : ChekhovFock.IsHiattFlip ω twoSquares.side twoSquaresSwap.side 0 2 1 0
      (ChekhovFock.hiattFlipEquiv (R := R) ω twoSquares.side 0 2 1 0 (by decide) rfl hi) :=
    HiattFlipSanity.isHiattFlip_hiattFlipEquiv ω twoSquares.side 0 2 1 0 (by decide) rfl hi
  exact ⟨rfl, fun _ _ => rfl, rfl, rfl, _, hflip,
    not_isHiattChange_twoSquares_swap ω hω _ hflip⟩

/-- A re-indexing that no isotopy realises gives no coordinate change.  In the disjoint union of
two squares, exchanging the labels of the two squares matches the sides of the faces, exchanged
too; but when `ω ^ 8 ≠ 1`, an isomorphism which sends every balanced monomial to the monomial
with the exchanged labels is not a coordinate change from the triangulation to itself: no
isotopy moves an edge to the other square. -/
theorem not_isHiattChange_twoSquares_shift (ω : Rˣ) (hω : ω ^ 8 ≠ 1)
    (θ : ChekhovFock.balancedFraction ω twoSquares.side ≃ₐ[R]
      ChekhovFock.balancedFraction ω twoSquares.side)
    (hθ : ∀ k ∈ Surface.balancedExponents twoSquares.side,
      ∀ x : ChekhovFock.balancedFraction ω twoSquares.side,
        (x : QuantumTorus.FractionField R ω (Surface.edgeForm twoSquares.side)) =
            toFractionField ω (Surface.edgeForm twoSquares.side)
              (ChekhovFock.monomial ω twoSquares.side k) →
          (θ x : QuantumTorus.FractionField R ω (Surface.edgeForm twoSquares.side)) =
            toFractionField ω (Surface.edgeForm twoSquares.side)
              (ChekhovFock.monomial ω twoSquares.side (k ∘ twoSquaresShift))) :
    ¬ IsHiattChange ω twoSquares twoSquares θ := by
  intro h
  have hU : IsClopen (twoSquaresIndex ⁻¹' {0}) :=
    (isClopen_discrete {0}).preimage continuous_twoSquaresIndex
  have hk : (2 • Pi.single 5 1 : Fin 10 → ℤ) ∈ Surface.balancedExponents twoSquares.side :=
    Surface.two_nsmul_mem_balancedExponents _ _
  have hmem := ChekhovFock.toFractionField_mem_balancedFraction ω twoSquares.side
    (ChekhovFock.monomial_mem_balanced (R := R) ω twoSquares.side hk)
  have hc := commute_of_isHiattChange_of_isClopen ω twoSquares twoSquares θ h _ hU
    ⟨_, hmem⟩ (fun e he => ?_) 1 ?_
  · rw [hθ _ hk ⟨_, hmem⟩ rfl] at hc
    have h1 := ChekhovFock.zpow_two_mul_edgeForm_eq_one_of_commute ω twoSquares.side hc
    have h2 : 2 * Surface.edgeForm twoSquares.side
        ((2 • Pi.single 5 1 : Fin 10 → ℤ) ∘ twoSquaresShift) (2 • Pi.single 1 1) = -8 := by
      decide
    rw [h2, zpow_neg, inv_eq_one] at h1
    exact hω (by exact_mod_cast h1)
  · -- an edge in the first square is an edge of the faces `0, 1`
    obtain ⟨f, k, rfl⟩ := twoSquares.side_surjective e
    have hp : twoSquares.faceMap f ⟨Surface.sideAt k (1 / 2),
        Surface.sideAt_mem k (by norm_num) (by norm_num)⟩ ∈
        twoSquares.edgeSet (twoSquares.side f k) :=
      twoSquares.faceMap_mem_edgeSet (Surface.sideAt_add_two k (1 / 2))
    have hf : (![0, 0, 1, 1] : Fin 4 → Fin 2) f = 0 := he hp
    have h0 : ∀ (f : Fin 4) (k : Fin 3), (![0, 0, 1, 1] : Fin 4 → Fin 2) f = 0 →
        Surface.edgeForm twoSquares.side (2 • Pi.single 5 1 : Fin 10 → ℤ)
          (2 • Pi.single (twoSquares.side f k) 1) = 0 := by
      decide
    exact ChekhovFock.commute_toFractionField_monomial_of_edgeForm_eq_zero ω _ (h0 f k hf)
  · -- the edge `1` lies in the first square
    rintro _ ⟨f, k, x, hs, -, rfl⟩
    have h0 : ∀ (f : Fin 4) (k : Fin 3), twoSquares.side f k = 1 →
        (![0, 0, 1, 1] : Fin 4 → Fin 2) f = 0 := by
      decide
    exact h0 f k hs

/-- The isomorphism of the previous test exists: exchanging the labels of the two squares
matches the sides of the faces, exchanged too, so there is an isomorphism which sends every
balanced monomial to the monomial with the exchanged labels, and when `ω ^ 8 ≠ 1` it is not a
coordinate change from the two squares to themselves. -/
theorem exists_algEquiv_not_isHiattChange_twoSquares (ω : Rˣ) (hω : ω ^ 8 ≠ 1) :
    (∀ f k, twoSquares.side (twoSquaresSwapFace f) k = twoSquaresShift (twoSquares.side f k)) ∧
      ∃ θ : ChekhovFock.balancedFraction ω twoSquares.side ≃ₐ[R]
          ChekhovFock.balancedFraction ω twoSquares.side,
        (∀ k ∈ Surface.balancedExponents twoSquares.side,
          ∀ x : ChekhovFock.balancedFraction ω twoSquares.side,
            (x : QuantumTorus.FractionField R ω (Surface.edgeForm twoSquares.side)) =
                toFractionField ω (Surface.edgeForm twoSquares.side)
                  (ChekhovFock.monomial ω twoSquares.side k) →
              (θ x : QuantumTorus.FractionField R ω (Surface.edgeForm twoSquares.side)) =
                toFractionField ω (Surface.edgeForm twoSquares.side)
                  (ChekhovFock.monomial ω twoSquares.side (k ∘ twoSquaresShift))) ∧
          ¬ IsHiattChange ω twoSquares twoSquares θ := by
  have hs : ∀ f k, twoSquares.side (twoSquaresSwapFace f) k =
      twoSquaresShift (twoSquares.side f k) := by
    decide
  have hside : ∀ f k,
      twoSquares.side (twoSquaresSwapFace f) (k + (fun _ : Fin 4 => (0 : Fin 3)) f) =
        twoSquaresShift (twoSquares.side f k) := fun f k => by
    rw [add_zero]
    exact hs f k
  exact ⟨hs, _,
    ChekhovFock.coe_reindexEquiv twoSquares.side twoSquares.side twoSquaresShift
      twoSquaresSwapFace (fun _ => 0) hside ω,
    not_isHiattChange_twoSquares_shift ω hω _
      (ChekhovFock.coe_reindexEquiv twoSquares.side twoSquares.side twoSquaresShift
        twoSquaresSwapFace (fun _ => 0) hside ω)⟩

end Components

/-! ### The square cut by its two diagonals -/

section Square

open Surface.IdealTriangulation

variable {R : Type*} [CommRing R] [IsDomain R]

/-- The values of Hiatt's coordinate change of a diagonal exchange on the unit square without
its corners, cut by the diagonal `0` into the faces with sides `1, 2, 0` and `0, 3, 4`: the
monomial with a balanced exponent `k` of the square cut by the other diagonal goes to the
factor `F s` with index `s = (k 1 - k 2 + k 3 - k 4) / 2` in the square of the generator of the
old diagonal, times the monomial whose exponent `k'` is `k` away from the diagonal and
`k 2 + k 4 - k 0` at the diagonal. -/
theorem square_value (ω : Rˣ)
    (θ : ChekhovFock.balancedFraction ω squareFlip.side ≃ₐ[R]
      ChekhovFock.balancedFraction ω square.side)
    (h : ChekhovFock.IsHiattFlip ω square.side squareFlip.side 0 2 1 0 θ) (k : Fin 5 → ℤ)
    (hk : Even (k 2 + k 3 + k 0) ∧ Even (k 0 + k 4 + k 1))
    (x : ChekhovFock.balancedFraction ω squareFlip.side)
    (hx : (x : QuantumTorus.FractionField R ω (Surface.edgeForm squareFlip.side)) =
      toFractionField ω (Surface.edgeForm squareFlip.side)
        (ChekhovFock.monomial ω squareFlip.side k)) (s : ℤ) (k' : Fin 5 → ℤ)
    (hs : (k 1 - k 2 + k 3 - k 4) / 2 = s) (hk' : Function.update k 0 (k 2 + k 4 - k 0) = k') :
    (θ x : QuantumTorus.FractionField R ω (Surface.edgeForm square.side)) =
      ChekhovFock.flipFactor (ω ^ 4)
          (toFractionField ω (Surface.edgeForm square.side)
            (ChekhovFock.monomial ω square.side (2 • Pi.single 0 1))) s *
        toFractionField ω (Surface.edgeForm square.side)
          (ChekhovFock.monomial ω square.side k') := by
  have hmem : k ∈ Surface.balancedExponents squareFlip.side := by
    intro f
    rw [squareFlip_side]
    fin_cases f
    · exact hk.1
    · exact hk.2
  rw [← hs, ← hk']
  exact h.2.2.2 k hmem x hx

/-- The image in the skew field of fractions of the Weyl ordered monomial with exponent `k` of
the Chekhov–Fock algebra of an ideal triangulation. -/
noncomputable def mono {S : Type*} [TopologicalSpace S] {F E : Type*} [Fintype F] (ω : Rˣ)
    (T : Surface.IdealTriangulation S F E) (k : E → ℤ) :
    QuantumTorus.FractionField R ω (Surface.edgeForm T.side) :=
  toFractionField ω (Surface.edgeForm T.side) (ChekhovFock.monomial ω T.side k)

/-- The monomial with exponent `k` of the triangulation `T'` lies in the square root fraction
algebra, and the isomorphism `θ` sends it to the fraction `y` of the triangulation `T`. -/
def MapsMono {S : Type*} [TopologicalSpace S] {F E : Type*} [Fintype F] {ω : Rˣ}
    {T T' : Surface.IdealTriangulation S F E}
    (θ : ChekhovFock.balancedFraction ω T'.side ≃ₐ[R] ChekhovFock.balancedFraction ω T.side)
    (k : E → ℤ) (y : QuantumTorus.FractionField R ω (Surface.edgeForm T.side)) : Prop :=
  ∃ x : ChekhovFock.balancedFraction ω T'.side,
    (x : QuantumTorus.FractionField R ω (Surface.edgeForm T'.side)) = mono ω T' k ∧
      (θ x : QuantumTorus.FractionField R ω (Surface.edgeForm T.side)) = y

/-- A real coordinate change.  The unit square without its corners is cut by the diagonal from
`(0, 0)` to `(1, 1)`, labelled `0`, into two faces with sides `1, 2, 0` and `0, 3, 4`, and the
diagonal exchange replaces it by the diagonal from `(1, 0)` to `(0, 1)`.  There is a coordinate
change of Hiatt from the second triangulation to the first.  It sends the square of the
generator of the new diagonal to the inverse of the square `X 0` of the generator of the old
one, the square of the generator of the side `1` to `(1 + q X 0)` times itself, with
`q = ω ^ 4`, and the monomial of the three edges `0, 1, 2` to the monomial of the edges
`1, 2`. -/
theorem exists_isHiattChange_square (ω : Rˣ) :
    ∃ θ : ChekhovFock.balancedFraction ω squareFlip.side ≃ₐ[R]
        ChekhovFock.balancedFraction ω square.side,
      IsHiattChange ω square squareFlip θ ∧
      MapsMono θ (2 • Pi.single 0 1) (mono ω square (2 • Pi.single 0 1))⁻¹ ∧
      MapsMono θ (2 • Pi.single 1 1)
        ((1 + ((ω ^ 4 : Rˣ) : R) • mono ω square (2 • Pi.single 0 1)) *
          mono ω square (2 • Pi.single 1 1)) ∧
      MapsMono θ (Pi.single 0 1 + Pi.single 1 1 + Pi.single 2 1)
        (mono ω square (Pi.single 1 1 + Pi.single 2 1)) := by
  have hex : square.IsDiagonalExchange squareFlip 0 2 1 0 :=
    Surface.IdealTriangulationMovesSanity.isDiagonalExchange_square.1
  obtain ⟨θ, hflip, hch⟩ := exists_isHiattChange_of_isDiagonalExchange (R := R) ω square
    squareFlip 0 2 1 0 hex (by decide)
  have hmem : ∀ k : Fin 5 → ℤ, Even (k 2 + k 3 + k 0) ∧ Even (k 0 + k 4 + k 1) →
      mono (R := R) ω squareFlip k ∈ ChekhovFock.balancedFraction ω squareFlip.side := by
    intro k hk
    refine ChekhovFock.toFractionField_mem_balancedFraction ω squareFlip.side
      (ChekhovFock.monomial_mem_balanced ω squareFlip.side ?_)
    intro f
    rw [squareFlip_side]
    fin_cases f
    · exact hk.1
    · exact hk.2
  refine ⟨θ, hch, ⟨⟨_, hmem _ (by decide)⟩, rfl, ?_⟩, ⟨⟨_, hmem _ (by decide)⟩, rfl, ?_⟩,
    ⟨⟨_, hmem _ (by decide)⟩, rfl, ?_⟩⟩
  · rw [square_value ω θ hflip _ (by decide) _ rfl 0 (-(2 • Pi.single 0 1)) (by decide)
      (by decide), HiattFlipSanity.flipFactor_zero, one_mul]
    exact (ChekhovFock.inv_toFractionField_monomial ω square.side _).symm
  · rw [square_value ω θ hflip _ (by decide) _ rfl 1 (2 • Pi.single 1 1) (by decide)
      (by decide), HiattFlipSanity.flipFactor_one]
    rfl
  · rw [square_value ω θ hflip _ (by decide) _ rfl 0 (Pi.single 1 1 + Pi.single 2 1) (by decide)
      (by decide), HiattFlipSanity.flipFactor_zero, one_mul]
    rfl

end Square

end Skein.HiattChangeSanity
