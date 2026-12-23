/-
Tests for the series of configuration space integrals of a link.
-/
import Canon.Jacobi.KnotSeries
import Canon.Jacobi.Product
import Canon.Lemmas.Jacobi.Invariance.Renaming
import Canon.Lemmas.Links2.LinkIntegral.LowDegree
import Canon.Published2.LinkIntegral.Integral.Sanity
import Canon.Published2.LinkIntegral.Series

/-!
# Tests for `Canon.Published2.LinkIntegral.Series`

For a knot the series is the one of the configuration space integrals of a knot.  Its part of
degree zero is the empty diagram, and the part of degree one of a link with two components is
given by the integrals of the chords on the components and the linking number.
-/

namespace Published2.LinkIntegral.SeriesSanity

open Jacobi Jacobi.Diagram
open scoped Manifold

variable {S : Type} [Fintype S] [LinearOrder S]

/-- Property: the legs on a circle are in the order of their numbers. -/
theorem legs_diagramOn {t : ℕ} (c : S → ℕ) (G : Diagram (Fin t) (Σ i, Fin (c i)))
    (hG : G.IsLegLinked) (i : S) :
    (diagramOn c G hG).legs i = List.ofFn fun j : Fin (c i) => (⟨i, j⟩ : Σ i, Fin (c i)) :=
  (List.ofFn_eq_map ..).symm

/-- Property: for a knot the terms are those of its series of configuration space integrals. -/
theorem term_knot (k : Type*) [Field k] [CharZero k] [Algebra ℝ k]
    (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (n : ℕ) :
    term k (fun _ : Unit => γ) n = knotConfigurationTerm k γ n := by
  rw [term, knotConfigurationTerm]
  refine Finset.sum_nbij' (fun p => p.2) (fun s => (2 * n - s, s)) (fun p hp => ?_) (fun s hs => ?_)
    (fun p hp => ?_) (fun _ _ => rfl) ?_
  · have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    exact Finset.mem_range.2 (by omega)
  · have := Finset.mem_range.1 hs
    exact Finset.HasAntidiagonal.mem_antidiagonal.2 (by omega)
  · have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    exact Prod.ext (by simp only; omega) rfl
  rintro ⟨t, s⟩ hp
  obtain rfl : t = 2 * n - s := by
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    simp only at this
    omega
  rw [Finset.sum_eq_single (fun _ => s)]
  rotate_left
  · intro c hc hne
    exact absurd (funext fun _ => by simpa using (Finset.mem_piAntidiag.1 hc).1) hne
  · exact fun h => absurd (Finset.mem_piAntidiag.2 (by simp)) h
  set t := 2 * n - s
  let g : (Σ _ : Unit, Fin s) ≃ Fin s := Equiv.uniqueSigma fun _ : Unit => Fin s
  have hg : ∀ l : Fin s, g ⟨(), l⟩ = l := fun _ => rfl
  let F : Diagram (Fin t) (Fin s) → ClosedSpace k := fun D =>
    algebraMap ℝ k (D.knotConfigurationIntegral γ / circleNamingCount t s) • D.closedClass k
  have key : ∀ G : {G : Diagram (Fin t) (Σ _ : Unit, Fin s) // G.IsLoopFree ∧ G.IsLegLinked},
      algebraMap ℝ k (integral gaussForm (diagramOn (fun _ => s) G.1 G.2.2)
        (firstHalves (c := fun _ : Unit => s) G.1) (fun _ => γ) /
        numberings t fun _ : Unit => s) •
      TangleSpace.of k (fun _ => SiteKind.circle) (diagramOn (fun _ => s) G.1 G.2.2) =
        F (G.1.map (TangleDiagram.halfEdgeEquiv (Equiv.refl _) g)) := by
    rintro ⟨G, h1, h2⟩
    have h2' := Invariance.isLegLinked_rename (Equiv.refl _) g h2
    have hiso : TangleDiagram.Iso (fun _ => SiteKind.circle) (diagramOn (fun _ => s) G h2)
        (Diagram.toTangleDiagram _ h2') := by
      refine ⟨Equiv.refl _, g, rfl, fun _ => ?_⟩
      show (List.finRange s).IsRotated (((List.finRange s).map (Sigma.mk ())).map g)
      rw [List.map_map, show (g ∘ Sigma.mk ()) = id from rfl, List.map_id]
    have hI := IntegralSanity.integral_iso IntegralSanity.gaussForm_swap hiso
      (isEdgeDirection_firstHalves G) (Invariance.isEdgeDirection_edgeTails _) fun _ => γ
    refine congrArg₂ (· • ·) (congrArg _ (congrArg₂ (· / ·)
      (hI.symm.trans (IntegralSanity.integral_knot _ h2' γ)) ?_)) ?_
    · rw [Diagram.circleNamingCount, numberings, Finset.prod_const, Finset.card_univ,
        Fintype.card_unit, pow_one]
    · rw [Diagram.closedClass, dif_pos h2', TangleSpace.of_iso hiso]
  have hmap : ∀ G : Diagram (Fin t) (Σ _ : Unit, Fin s),
      (G.map (TangleDiagram.halfEdgeEquiv (Equiv.refl _) g)).map
        (TangleDiagram.halfEdgeEquiv (Equiv.refl _) g).symm = G := fun G => by
    rw [Diagram.map_map, Equiv.self_trans_symm, Diagram.map_refl]
  have hmap' : ∀ D : Diagram (Fin t) (Fin s),
      (D.map (TangleDiagram.halfEdgeEquiv (Equiv.refl _) g).symm).map
        (TangleDiagram.halfEdgeEquiv (Equiv.refl _) g) = D := fun D => by
    rw [Diagram.map_map, Equiv.symm_trans_self, Diagram.map_refl]
  calc _ = ∑ᶠ G ∈ {G : Diagram (Fin t) (Σ _ : Unit, Fin s) | G.IsLoopFree ∧ G.IsLegLinked},
        F (G.map (TangleDiagram.halfEdgeEquiv (Equiv.refl _) g)) :=
        (finsum_congr key).trans (finsum_subtype_eq_finsum_cond
          (f := fun G : Diagram (Fin t) (Σ _ : Unit, Fin s) =>
            F (G.map (TangleDiagram.halfEdgeEquiv (Equiv.refl _) g)))
          fun G => G.IsLoopFree ∧ G.IsLegLinked)
    _ = ∑ᶠ D ∈ {D : Diagram (Fin t) (Fin s) | D.IsLoopFree ∧ D.IsLegLinked}, F D := by
        refine finsum_mem_eq_of_bijOn _ (Set.InvOn.bijOn
          (f' := fun D => D.map (TangleDiagram.halfEdgeEquiv (Equiv.refl _) g).symm)
          ⟨fun G _ => hmap G, fun D _ => hmap' D⟩ (fun G hG => ?_) fun D hD => ?_) fun _ _ => rfl
        · exact ⟨(Invariance.isLoopFree_rename_iff _ g G).2 hG.1,
            Invariance.isLegLinked_rename _ g hG.2⟩
        · exact ⟨(Invariance.isLoopFree_rename_iff (Equiv.refl _) g.symm D).2 hD.1,
            Invariance.isLegLinked_rename (Equiv.refl _) g.symm hD.2⟩
    _ = ∑ᶠ D ∈ {D : Diagram (Fin t) (Fin s) | D.IsLoopFree}, F D := by
        refine finsum_mem_inter_support_eq' _ _ _ fun D hD => ⟨And.left, fun h => ⟨h, ?_⟩⟩
        by_contra hn
        exact hD (by simp only [F]; rw [Diagram.closedClass, dif_neg hn, smul_zero])
    _ = _ := by
        simp only [smul_finsum, F, smul_smul, map_inv₀, map_mul, map_natCast, div_eq_inv_mul, t]

/-- Property: for a knot the series is its series of configuration space integrals. -/
theorem series_knot (k : Type*) [Field k] [CharZero k] [Algebra ℝ k]
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (n : ℕ) :
    (series k fun _ : Unit => K 0).1 n =
      PowerSeries.coeff n (knotConfigurationSeries k K).1 :=
  (term_knot k (K 0) n).trans (PowerSeries.coeff_mk _ _).symm

variable (k : Type*) [CommRing k] [Algebra ℝ k]

/-- Value: the part of degree zero is the empty diagram. -/
theorem term_zero (γ : S → ℝ → EuclideanSpace ℝ (Fin 3)) :
    term k γ 0 = TangleSpace.of k _ (TangleDiagram.empty S) :=
  LinkIntegral.term_zero k γ

/-- Value: the series begins with the empty diagram. -/
theorem series_zero (γ : S → ℝ → EuclideanSpace ℝ (Fin 3)) :
    (series k γ).1 0 = TangleSpace.of k _ (TangleDiagram.empty S) :=
  term_zero k γ

/-- The named diagrams with one chord give the class of the chord times its integral. -/
theorem finsum_chord {m : ℕ} {c : Fin m → ℕ} (i j : Fin m) (g : Fin 2 ≃ Σ i, Fin (c i))
    (hg : ∀ a, ((IntegralSanity.chordBetween i j).legs a).map g =
      (List.finRange (c a)).map (Sigma.mk a)) (γ : Fin m → ℝ → EuclideanSpace ℝ (Fin 3)) (N : ℕ) :
    ∑ᶠ G : {G : Diagram (Fin 0) (Σ i, Fin (c i)) // G.IsLoopFree ∧ G.IsLegLinked},
      algebraMap ℝ k (integral gaussForm (diagramOn c G.1 G.2.2)
        (firstHalves G.1) γ / N) •
      TangleSpace.of k (fun _ => SiteKind.circle) (diagramOn c G.1 G.2.2) =
    algebraMap ℝ k (integral gaussForm (IntegralSanity.chordBetween i j) {Sum.inr 0} γ / N) •
      TangleSpace.of k (fun _ => SiteKind.circle) (IntegralSanity.chordBetween i j) := by
  let e : HalfEdge (Fin 0) (Fin 2) ≃ HalfEdge (Fin 0) (Σ i, Fin (c i)) :=
    TangleDiagram.halfEdgeEquiv (Equiv.refl _) g
  have hG : ∀ G : Diagram (Fin 0) (Σ i, Fin (c i)), G = singleChord.map e := fun G => by
    rw [← Diagram.eq_singleChord (G.map e.symm), Diagram.map_map, Equiv.symm_trans_self,
      Diagram.map_refl]
  have h₀ : (singleChord.map e).IsLoopFree ∧ (singleChord.map e).IsLegLinked :=
    ⟨(Invariance.isLoopFree_rename_iff (Equiv.refl _) g _).2 isLoopFree_singleChord,
      fun v => v.elim0⟩
  refine (finsum_eq_single _ ⟨_, h₀⟩ fun G hne => absurd (Subtype.ext (hG G.1)) hne).trans ?_
  have hiso : TangleDiagram.Iso (fun _ => SiteKind.circle) (IntegralSanity.chordBetween i j)
      (diagramOn c _ h₀.2) :=
    ⟨Equiv.refl _, g, rfl, fun a => (hg a).symm ▸ List.IsRotated.refl _⟩
  have hT : singleChord.IsEdgeDirection {Sum.inr 0} := by
    rintro (⟨v, -⟩ | l)
    · exact v.elim0
    · fin_cases l <;> simp [singleChord]
  rw [TangleSpace.of_iso hiso]
  refine congrArg (· • _) (congrArg _ (congrArg (· / _) ?_))
  exact IntegralSanity.integral_iso IntegralSanity.gaussForm_swap hiso hT
    (isEdgeDirection_firstHalves _) γ

/-- Value: the part of degree one of a link with two components is the sum of the chords on the
components, with half of their integrals, and of the chord between them, with their linking
number. -/
theorem term_one (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2) :
    term k L 1 =
      algebraMap ℝ k (integral gaussForm (IntegralSanity.chordBetween 0 0) {Sum.inr 0} L / 2) •
        TangleSpace.of k _ (IntegralSanity.chordBetween 0 0) +
      algebraMap ℝ k (integral gaussForm (IntegralSanity.chordBetween 1 1) {Sum.inr 0} L / 2) •
        TangleSpace.of k _ (IntegralSanity.chordBetween 1 1) +
      (L.linkingNumber 0 1 : k) • TangleSpace.of k _ (IntegralSanity.chordBetween 0 1) := by
  have ha : Finset.HasAntidiagonal.antidiagonal (2 * 1) = {(2, 0), (1, 1), (0, 2)} := by decide
  rw [term, ha, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  have h0 : ∀ c ∈ (Finset.univ : Finset (Fin 2)).piAntidiag 0,
      IsEmpty {G : Diagram (Fin 2) (Σ i, Fin (c i)) // G.IsLoopFree ∧ G.IsLegLinked} := by
    refine fun c hc => ⟨fun G => ?_⟩
    obtain ⟨l, -⟩ := G.2.2 (0 : Fin 2)
    have h : c l.1 = 0 := Finset.sum_eq_zero_iff.1 (Finset.mem_piAntidiag.1 hc).1 l.1
      (Finset.mem_univ _)
    exact absurd l.2.2 (by omega)
  have h1 : ∀ c ∈ (Finset.univ : Finset (Fin 2)).piAntidiag 1,
      IsEmpty {G : Diagram (Fin 1) (Σ i, Fin (c i)) // G.IsLoopFree ∧ G.IsLegLinked} := by
    refine fun c hc => ⟨fun G => ?_⟩
    have hs : Subsingleton (Σ i, Fin (c i)) := Fintype.card_le_one_iff_subsingleton.1 (by
      rw [Fintype.card_sigma]
      simpa using (Finset.mem_piAntidiag.1 hc).1.le)
    have h : ∀ i : Fin 3, ∃ l, G.1.pair (Sum.inl ((0 : Fin 1), i)) = Sum.inr l := fun i => by
      rcases hp : G.1.pair (Sum.inl ((0 : Fin 1), i)) with ⟨v, j⟩ | l
      · refine absurd ?_ (G.2.1 (Sum.inl ((0 : Fin 1), i)))
        rw [hp]
        exact congrArg Sum.inl (Subsingleton.elim (α := Fin 1) _ _)
      · exact ⟨l, rfl⟩
    obtain ⟨l, hl⟩ := h 0
    obtain ⟨l', hl'⟩ := h 1
    have := G.1.pair.injective (hl.trans ((congrArg Sum.inr (hs.elim l l')).trans hl'.symm))
    simp at this
  have h2 : (Finset.univ : Finset (Fin 2)).piAntidiag 2 = {![2, 0], ![0, 2], ![1, 1]} := by
    decide
  rw [Finset.sum_eq_zero fun c hc => ?_, Finset.sum_eq_zero fun c hc => ?_, zero_add, zero_add]
  rotate_left
  · have := h1 c hc
    exact finsum_of_isEmpty _
  · have := h0 c hc
    exact finsum_of_isEmpty _
  refine (Finset.sum_congr h2 fun _ _ => rfl).trans ?_
  rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide), add_assoc]
  let g₀ : Fin 2 ≃ Σ i, Fin (![2, 0] i) := Equiv.ofBijective ![⟨0, (0 : Fin 2)⟩, ⟨0, (1 : Fin 2)⟩]
    (by decide)
  let g₁ : Fin 2 ≃ Σ i, Fin (![0, 2] i) := Equiv.ofBijective ![⟨1, (0 : Fin 2)⟩, ⟨1, (1 : Fin 2)⟩]
    (by decide)
  let g₂ : Fin 2 ≃ Σ i, Fin (![1, 1] i) := Equiv.ofBijective ![⟨0, (0 : Fin 1)⟩, ⟨1, (0 : Fin 1)⟩]
    (by decide)
  refine congrArg₂ (· + ·) ((finsum_chord k 0 0 g₀ (by decide) L _).trans ?_) (congrArg₂ (· + ·)
    ((finsum_chord k 1 1 g₁ (by decide) L _).trans ?_)
    ((finsum_chord k 0 1 g₂ (by decide) L _).trans ?_))
  · rw [show numberings 0 ![2, 0] = 2 by decide, Nat.cast_two]
  · rw [show numberings 0 ![0, 2] = 2 by decide, Nat.cast_two]
  · rw [IntegralSanity.integral_chordBetween_eq_linkingNumber L (by decide),
      show numberings 0 ![1, 1] = 1 by decide, Nat.cast_one, div_one, map_intCast]

end Published2.LinkIntegral.SeriesSanity
