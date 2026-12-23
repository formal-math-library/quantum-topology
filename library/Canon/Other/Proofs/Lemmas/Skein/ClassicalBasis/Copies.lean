import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.CrossinglessInvariance
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Push

/-!
# Parallel copies of the curves of a lamination

An isotopy of diagrams without crossings matches their curves, so that selected curves go to
isotopic selections. Hence, if diagrams made of parallel copies of the curves of two laminations,
in the numbers given by the weights, are isotopic, then so are the laminations; and such diagrams
exist for every lamination, as each curve of a diagram without crossings can be pushed off.
-/

noncomputable section

open Set Metric Polynomial
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

namespace CurveDiagram

variable {D D' : CurveDiagram S}

@[simp]
lemma image_select {n : ℕ} (f : Fin n → Fin D.numCurves) (hf : Function.Injective f) :
    (D.select f hf).image = ⋃ m, D.component (f m) :=
  rfl

/-- A selection of one curve is that curve alone. -/
lemma single_isIsotopic_select (k : Fin D.numCurves) :
    (D.single k).IsIsotopic
      (D.select (fun _ : Fin 1 => k) (Function.injective_of_subsingleton _)) :=
  .of_image_eq rfl

/-- A family of diagrams carries a selection of curves to the same selection at the end. -/
lemma IsFamilyFrom.select_isIsotopic {Φ : Fin D.numCurves → ℝ → ℝ → S.carrier}
    (hΦ : D.IsFamilyFrom Φ) {n : ℕ} (f : Fin n → Fin D.numCurves) (hf : Function.Injective f)
    (h : ⋃ m, Φ (f m) 1 '' paramDomain (D.isArc (f m)) = D'.image) :
    (D.select f hf).IsIsotopic D' :=
  .rel _ _ ⟨fun m => Φ (f m), ⟨fun m => hΦ.1 (f m), fun s => (CurveDiagram.select
    ⟨D.numCurves, D.isArc, fun i => Φ i s, hΦ.2.1 s⟩ f hf).isTransverse,
    fun m => hΦ.2.2 (f m)⟩, h⟩

/-- A curve is an arc if and only if it meets a marked point. -/
lemma isArc_iff_nonempty (D : CurveDiagram S) (i : Fin D.numCurves) :
    D.isArc i = true ↔ (D.component i ∩ (S.marked : Set S.carrier)).Nonempty := by
  refine ⟨fun hi => ⟨_, mem_image_of_mem _ (hi ▸ endParam_mem_paramDomain false),
    D.isTransverse.end_mem_marked hi false⟩, ?_⟩
  rintro ⟨_, ⟨t, ht, rfl⟩, hm⟩
  exact ((D.isTransverse.mem_marked_iff ht).1 hm).1

/-- Isotopic single curves are both arcs or both loops. -/
lemma isArc_eq_of_single_isIsotopic {i : Fin D.numCurves} {j : Fin D'.numCurves}
    (h : (D.single i).IsIsotopic (D'.single j)) : D.isArc i = D'.isArc j := by
  have := h.image_inter_marked
  rw [image_single, image_single] at this
  exact Bool.eq_iff_iff.2 (by rw [isArc_iff_nonempty, isArc_iff_nonempty, this])

/-- Selections of corresponding curves are isotopic. -/
def IsMatching (D D' : CurveDiagram S) (ε : Fin D.numCurves ≃ Fin D'.numCurves) : Prop :=
  ∀ {n : ℕ} (f : Fin n → Fin D.numCurves) (hf : Function.Injective f),
    (D.select f hf).IsIsotopic (D'.select (ε ∘ f) (ε.injective.comp hf))

lemma IsMatching.single_isIsotopic {ε : Fin D.numCurves ≃ Fin D'.numCurves}
    (h : D.IsMatching D' ε) (k : Fin D.numCurves) :
    (D.single k).IsIsotopic (D'.single (ε k)) :=
  (Relation.EqvGen.trans _ _ _ (single_isIsotopic_select k)
    (Relation.EqvGen.trans _ _ _ (h _ _) (Relation.EqvGen.symm _ _
        (CurveDiagram.IsIsotopic.of_image_eq rfl))))

/-- The curves at the end of a family without crossings match those at the start. -/
lemma IsFamilyFrom.exists_matching {Φ : Fin D.numCurves → ℝ → ℝ → S.carrier}
    (hΦ : D.IsFamilyFrom Φ) (hD : D.IsCrossingless)
    (himg : ⋃ i, Φ i 1 '' paramDomain (D.isArc i) = D'.image) :
    D'.IsCrossingless ∧ ∃ ε : Fin D.numCurves ≃ Fin D'.numCurves, D.IsMatching D' ε ∧
      ∀ i, Φ i 1 '' paramDomain (D.isArc i) = D'.component (ε i) := by
  let E : CurveDiagram S := ⟨D.numCurves, D.isArc, fun i => Φ i 1, hΦ.2.1 1⟩
  have hE : E.IsCrossingless := (hΦ.isCrossingless_iff 1).2 hD
  have hEimg : E.image = D'.image := himg
  obtain ⟨ε, hε⟩ := hE.exists_equiv hEimg
  refine ⟨(isCrossingless_iff_of_image_eq hEimg).1 hE, ε, fun f hf => ?_, fun i => (hε i).1.symm⟩
  refine hΦ.select_isIsotopic f hf ?_
  rw [image_select]
  exact iUnion_congr fun m => (hε (f m)).1.symm

/-- **An isotopy of diagrams without crossings matches their curves.** -/
theorem IsIsotopic.exists_matching (h : D.IsIsotopic D') (hD : D.IsCrossingless) :
    D'.IsCrossingless ∧ ∃ ε, D.IsMatching D' ε := by
  suffices key : (D.IsCrossingless ↔ D'.IsCrossingless) ∧
      (D.IsCrossingless → ∃ ε, D.IsMatching D' ε) from ⟨key.1.1 hD, key.2 hD⟩
  clear hD
  induction h with
  | rel a b hab =>
    obtain ⟨Φ, hΦ, himg⟩ := hab
    exact ⟨⟨fun ha => (hΦ.exists_matching ha himg).1, fun hb => (hΦ.isCrossingless_iff 1).1
      ((isCrossingless_iff_of_image_eq
        (D := ⟨a.numCurves, a.isArc, fun i => Φ i 1, hΦ.2.1 1⟩) himg).2 hb)⟩,
      fun ha => (hΦ.exists_matching ha himg).2.imp fun _ h => h.1⟩
  | refl a => exact ⟨Iff.rfl, fun _ => ⟨Equiv.refl _, fun _ _ => .refl _⟩⟩
  | symm a b _ ih =>
    refine ⟨ih.1.symm, fun hb => ?_⟩
    obtain ⟨ε, hε⟩ := ih.2 (ih.1.2 hb)
    refine ⟨ε.symm, fun f hf => Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _
      (hε (ε.symm ∘ f) (ε.symm.injective.comp hf)) (CurveDiagram.IsIsotopic.of_image_eq ?_))⟩
    simp
  | trans a b c _ _ ih₁ ih₂ =>
    refine ⟨ih₁.1.trans ih₂.1, fun ha => ?_⟩
    obtain ⟨ε, hε⟩ := ih₁.2 ha
    obtain ⟨η, hη⟩ := ih₂.2 (ih₁.1.1 ha)
    exact ⟨ε.trans η, fun f hf => Relation.EqvGen.trans _ _ _ (hε f hf) (hη _ _)⟩

variable (hinv : ∀ {B B' : CurveDiagram S}, B.IsCrossingless → B'.IsCrossingless →
  B.IsIsotopic B' → ∀ k : ℕ, (∃ f : closedBall (0 : ℂ) 1 → S.carrier, Topology.IsEmbedding f ∧
      f '' {z | ‖(z : ℂ)‖ = 1} = B.image ∧
      (f '' {z | ‖(z : ℂ)‖ < 1} ∩ S.marked).ncard = k) →
    ∃ f : closedBall (0 : ℂ) 1 → S.carrier, Topology.IsEmbedding f ∧
      f '' {z | ‖(z : ℂ)‖ = 1} = B'.image ∧
      (f '' {z | ‖(z : ℂ)‖ < 1} ∩ S.marked).ncard = k)
include hinv

/-- A diagram without crossings whose curves are isotopic to curves of an irreducible one is
irreducible. -/
lemma IsIrreducible.of_single_isIsotopic (hD' : D'.IsIrreducible) (hD : D.IsCrossingless)
    (h : ∀ k, ∃ i, (D.single k).IsIsotopic (D'.single i)) : D.IsIrreducible := by
  refine ⟨hD, fun k ⟨f, hf, hcirc, hk⟩ => ?_⟩
  obtain ⟨i, hi⟩ := h k
  have hsingle : ∀ {G : CurveDiagram S}, G.IsCrossingless → ∀ j, (G.single j).IsCrossingless :=
    fun hG j _ _ s hs t ht e => ⟨Subsingleton.elim (α := Fin 1) _ _, (hG j j s hs t ht e).2⟩
  obtain ⟨g, hg, hgc, hgk⟩ := hinv (hsingle hD k) (hsingle hD'.1 i) hi _
    ⟨f, hf, by rw [image_single, hcirc], rfl⟩
  exact hD'.2 i ⟨g, hg, by rw [hgc, image_single],
    hgk.trans_le (isArc_eq_of_single_isIsotopic hi ▸ hk)⟩

end CurveDiagram

namespace IntegerLamination

/-- A diagram of parallel copies of a lamination: the curve `k` is a copy of the curve `ρ k`,
there are as many copies of each curve as its weight, and one copy of each is isotopic to the
lamination whatever the choice. -/
structure IsCopies (μ : IntegerLamination S) (G : CurveDiagram S)
    (ρ : Fin G.numCurves → Fin μ.numCurves) : Prop where
  isCrossingless : G.IsCrossingless
  single_isIsotopic : ∀ k, (G.single k).IsIsotopic (μ.single (ρ k))
  card_fiber : ∀ i, (Finset.univ.filter fun k => ρ k = i).card = μ.weight i
  select_isIsotopic : ∀ f (hf : Function.LeftInverse ρ f),
    (G.select f hf.injective).IsIsotopic μ.toCurveDiagram

namespace IsCopies

variable {μ : IntegerLamination S} {G : CurveDiagram S} {ρ : Fin G.numCurves → Fin μ.numCurves}

/-- A curve is a copy of the only curve of the lamination isotopic to it. -/
lemma apply_eq_iff (h : μ.IsCopies G ρ) {k : Fin G.numCurves} {i : Fin μ.numCurves} :
    ρ k = i ↔ (G.single k).IsIsotopic (μ.single i) :=
  ⟨fun e => e ▸ h.single_isIsotopic k, fun hi => by_contra fun hne => μ.not_isotopic _ _ hne
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (h.single_isIsotopic k)) hi)⟩

/-- Every curve of the lamination has a copy. -/
lemma exists_leftInverse (h : μ.IsCopies G ρ) : ∃ f, Function.LeftInverse ρ f := by
  have : ∀ i, ∃ k, ρ k = i := fun i => by
    obtain ⟨k, hk⟩ := Finset.card_pos.1 (h.card_fiber i ▸ μ.weight_pos i)
    exact ⟨k, (Finset.mem_filter.1 hk).2⟩
  choose f hf using this
  exact ⟨f, hf⟩

/-- A diagram isotopic to copies consists of copies. -/
lemma of_isIsotopic (h : μ.IsCopies G ρ) {G' : CurveDiagram S} (hG : G.IsIsotopic G') :
    ∃ ρ', μ.IsCopies G' ρ' := by
  obtain ⟨hG', ε, hε⟩ := hG.exists_matching h.isCrossingless
  refine ⟨ρ ∘ ε.symm, hG', fun k => ?_, fun i => ?_, fun f hf => ?_⟩
  · have := hε.single_isIsotopic (ε.symm k)
    rw [ε.apply_symm_apply] at this
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ this) (h.single_isIsotopic _)
  · rw [← h.card_fiber i]
    exact Finset.card_equiv ε.symm fun k => by simp
  · have hf' : Function.LeftInverse ρ (ε.symm ∘ f) := hf
    refine Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _
      (hε (ε.symm ∘ f) hf'.injective) (CurveDiagram.IsIsotopic.of_image_eq ?_)))
          (h.select_isIsotopic _ hf')
    simp

/-- The bangle is the class of a diagram of parallel copies. -/
lemma mk_eq_bangle (h : μ.IsCopies G ρ) : ClassicalSkeinAlgebra.mk G = μ.bangle := by
  classical
  rw [CurveDiagram.mk_eq_prod_single, bangle, classicalProduct,
    ← Finset.prod_fiberwise_of_maps_to (g := ρ) (t := Finset.univ) fun k _ => Finset.mem_univ _]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Bool.cond_self, map_pow, aeval_X, ← h.card_fiber i]
  exact Finset.prod_eq_pow_card fun k hk => ClassicalSkeinAlgebra.mk_eq_of_isIsotopic
    (h.apply_eq_iff.1 (Finset.mem_filter.1 hk).2)

end IsCopies

variable (hinv : ∀ {B B' : CurveDiagram S}, B.IsCrossingless → B'.IsCrossingless →
  B.IsIsotopic B' → ∀ k : ℕ, (∃ f : closedBall (0 : ℂ) 1 → S.carrier, Topology.IsEmbedding f ∧
      f '' {z | ‖(z : ℂ)‖ = 1} = B.image ∧
      (f '' {z | ‖(z : ℂ)‖ < 1} ∩ S.marked).ncard = k) →
    ∃ f : closedBall (0 : ℂ) 1 → S.carrier, Topology.IsEmbedding f ∧
      f '' {z | ‖(z : ℂ)‖ = 1} = B'.image ∧
      (f '' {z | ‖(z : ℂ)‖ < 1} ∩ S.marked).ncard = k)
include hinv

lemma IsCopies.isIrreducible {μ : IntegerLamination S} {G : CurveDiagram S}
    {ρ : Fin G.numCurves → Fin μ.numCurves} (h : μ.IsCopies G ρ) : G.IsIrreducible :=
  .of_single_isIsotopic hinv μ.isIrreducible h.isCrossingless
    fun k => ⟨ρ k, h.single_isIsotopic k⟩

/-- Laminations with isotopic diagrams and the same weight on isotopic curves are isotopic. -/
theorem isIsotopic_of_toCurveDiagram {μ ν : IntegerLamination S}
    (h : μ.toCurveDiagram.IsIsotopic ν.toCurveDiagram)
    (hw : ∀ i j, (μ.single i).IsIsotopic (ν.single j) → ν.weight j = μ.weight i) :
    μ.IsIsotopic ν := by
  classical
  let w : DiagramClass S → ℕ := fun c =>
    if h : ∃ i, Quot.mk _ (μ.single i) = c then μ.weight h.choose else 0
  have hwμ : ∀ i, μ.weight i = w (Quot.mk _ (μ.single i)) := fun i => by
    have hex : ∃ k, (Quot.mk _ (μ.single k) : DiagramClass S) = Quot.mk _ (μ.single i) := ⟨i, rfl⟩
    rw [show w _ = μ.weight hex.choose from dif_pos hex]
    congr 1
    by_contra hne
    exact μ.not_isotopic _ _ (Ne.symm hne) ((Relation.EqvGen.is_equivalence _).eqvGen_iff.1
      (Quot.eqvGen_exact hex.choose_spec))
  have hwν : ∀ j, ν.weight j = w (Quot.mk _ (ν.single j)) := fun j => by
    obtain ⟨-, ε, hε⟩ := h.exists_matching μ.isIrreducible.1
    have hj := hε.single_isIsotopic (ε.symm j)
    rw [ε.apply_symm_apply] at hj
    rw [← Quot.sound hj, ← hwμ]
    exact hw _ _ hj
  clear_value w
  clear hw
  suffices key : ∀ D D' : CurveDiagram S, D.IsIsotopic D' → ∀ μ ν : IntegerLamination S,
      μ.toCurveDiagram = D → ν.toCurveDiagram = D' →
      (∀ i, μ.weight i = w (Quot.mk _ (μ.single i))) →
      (∀ j, ν.weight j = w (Quot.mk _ (ν.single j))) → μ.IsIsotopic ν from
    key _ _ h μ ν rfl rfl hwμ hwν
  intro D D' hD
  induction hD with
  | rel a b hab =>
    rintro μ ν rfl rfl hμ hν
    obtain ⟨Φ, hΦ, himg⟩ := hab
    obtain ⟨-, ε, hε, hcomp⟩ := hΦ.exists_matching μ.isIrreducible.1 himg
    exact .rel _ _ ⟨Φ, ε, hΦ, fun i => ⟨hcomp i,
      by rw [hμ, hν, Quot.sound (hε.single_isIsotopic i)]⟩⟩
  | refl a =>
    rintro ⟨A, h₁, w₁, h₂, h₃⟩ ⟨B, k₁, w₂, k₂, k₃⟩ rfl hB hμ hν
    obtain rfl : B = A := hB
    obtain rfl : w₁ = w₂ := funext fun i => (hμ i).trans (hν i).symm
    exact .refl _
  | symm a b _ ih =>
    exact fun μ ν hμ hν h₁ h₂ => Relation.EqvGen.symm _ _ (ih ν μ hν hμ h₂ h₁)
  | trans a b c hab _ ih₁ ih₂ =>
    rintro μ ν rfl hν hμw hνw
    obtain ⟨hb, ε, hε⟩ := CurveDiagram.IsIsotopic.exists_matching hab μ.isIrreducible.1
    have hback : ∀ k, (μ.single (ε.symm k)).IsIsotopic (b.single k) := fun k => by
      have := hε.single_isIsotopic (ε.symm k)
      rwa [ε.apply_symm_apply] at this
    let β : IntegerLamination S :=
      { toCurveDiagram := b
        isIrreducible := CurveDiagram.IsIrreducible.of_single_isIsotopic hinv μ.isIrreducible hb
          fun k => ⟨ε.symm k, Relation.EqvGen.symm _ _ (hback k)⟩
        weight := fun k => w (Quot.mk _ (b.single k))
        weight_pos := fun k => by
          rw [← Quot.sound (hback k), ← hμw]
          exact μ.weight_pos _
        not_isotopic := fun i j hij hiso => μ.not_isotopic _ _ (ε.symm.injective.ne hij)
          (Relation.EqvGen.trans _ _ _ (hback i)
            (Relation.EqvGen.trans _ _ _ hiso (Relation.EqvGen.symm _ _ (hback j)))) }
    exact Relation.EqvGen.trans _ _ _ (ih₁ μ β rfl rfl hμw fun _ => rfl)
      (ih₂ β ν rfl hν (fun _ => rfl) hνw)

/-- **Laminations with isotopic diagrams of parallel copies are isotopic.** -/
theorem IsCopies.isIsotopic {μ ν : IntegerLamination S} {G G' : CurveDiagram S}
    {ρ : Fin G.numCurves → Fin μ.numCurves} {σ : Fin G'.numCurves → Fin ν.numCurves}
    (hμ : μ.IsCopies G ρ) (hν : ν.IsCopies G' σ) (h : G.IsIsotopic G') : μ.IsIsotopic ν := by
  classical
  obtain ⟨ρ', hμ'⟩ := hμ.of_isIsotopic h
  have key : ∀ {i j k}, ρ' k = i → σ k = j → (μ.single i).IsIsotopic (ν.single j) :=
    fun hk hk' => Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _ (hμ'.apply_eq_iff.1 hk)) (hν.apply_eq_iff.1 hk')
  have hw : ∀ i j, (μ.single i).IsIsotopic (ν.single j) → ν.weight j = μ.weight i :=
    fun i j hij => by
      rw [← hμ'.card_fiber i, ← hν.card_fiber j]
      refine congrArg Finset.card (Finset.filter_congr fun k _ => ?_)
      rw [hν.apply_eq_iff, hμ'.apply_eq_iff]
      exact ⟨fun hk => Relation.EqvGen.trans _ _ _ hk (Relation.EqvGen.symm _ _ hij),
        fun hk => Relation.EqvGen.trans _ _ _ hk hij⟩
  obtain ⟨g, hg⟩ := hν.exists_leftInverse
  obtain ⟨g', hg'⟩ := hμ'.exists_leftInverse
  have hiff : ∀ {i j k}, (μ.single i).IsIsotopic (ν.single j) → (ρ' k = i ↔ σ k = j) :=
    fun {i j k} hij => by
      rw [hν.apply_eq_iff, hμ'.apply_eq_iff]
      exact ⟨fun hk => Relation.EqvGen.trans _ _ _ hk hij,
        fun hk => Relation.EqvGen.trans _ _ _ hk (Relation.EqvGen.symm _ _ hij)⟩
  let τ : Fin μ.numCurves → Fin ν.numCurves := fun i => σ (g' i)
  have hτ : ∀ i, (μ.single i).IsIsotopic (ν.single (τ i)) := fun i => key (hg' i) rfl
  have hgτ : Function.LeftInverse ρ' (g ∘ τ) := fun i => (hiff (hτ i)).2 (hg (τ i))
  have hsurj : Function.Surjective τ := fun j => ⟨ρ' (g j),
    ((hiff (key rfl (hg j))).1 (hg' _) : σ (g' (ρ' (g j))) = j)⟩
  refine isIsotopic_of_toCurveDiagram hinv ?_ hw
  refine Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (hμ'.select_isIsotopic _ hgτ))
    (Relation.EqvGen.trans _ _ _ (CurveDiagram.IsIsotopic.of_image_eq ?_)
        (hν.select_isIsotopic g hg))
  rw [CurveDiagram.image_select, CurveDiagram.image_select]
  exact hsurj.iUnion_comp fun j => G'.component (g j)

omit hinv

/-- **Every lamination has a diagram of parallel copies**: a curve of a diagram without crossings
is pushed off the others as often as needed. -/
theorem exists_isCopies (μ : IntegerLamination S) : ∃ G ρ, μ.IsCopies G ρ := by
  classical
  suffices key : ∀ m, ∀ w : Fin μ.numCurves → ℕ, (∀ i, 0 < w i) → ∑ i, (w i - 1) = m →
      ∃ (G : CurveDiagram S) (ρ : Fin G.numCurves → Fin μ.numCurves), G.IsCrossingless ∧
        (∀ k, (G.single k).IsIsotopic (μ.single (ρ k))) ∧
        (∀ i, (Finset.univ.filter fun k => ρ k = i).card = w i) ∧
        ∀ f (hf : Function.LeftInverse ρ f),
          (G.select f hf.injective).IsIsotopic μ.toCurveDiagram by
    obtain ⟨G, ρ, h₁, h₂, h₃, h₄⟩ := key _ μ.weight μ.weight_pos rfl
    exact ⟨G, ρ, h₁, h₂, h₃, h₄⟩
  intro m
  induction m with
  | zero =>
    intro w hw hm
    refine ⟨μ.toCurveDiagram, id, μ.isIrreducible.1, fun k => .refl _, fun i => ?_,
      fun f hf => ?_⟩
    · have := (Finset.sum_eq_zero_iff.1 hm) i (Finset.mem_univ _)
      have := hw i
      simp [Finset.filter_eq']
      omega
    · obtain rfl : f = id := funext hf
      exact .of_image_eq rfl
  | succ m ih =>
    intro w hw hm
    obtain ⟨i₀, hi₀⟩ : ∃ i, 1 < w i := by
      by_contra! hle
      have : ∑ i, (w i - 1) = 0 := Finset.sum_eq_zero fun i _ => by have := hle i; omega
      omega
    let w' := Function.update w i₀ (w i₀ - 1)
    have hw' : ∀ i, w' i + (if i = i₀ then 1 else 0) = w i := fun i => by
      by_cases h : i = i₀
      · subst h; simp [w']; omega
      · simp [w', h]
    obtain ⟨G, ρ, hG, hsing, hcard, hsel⟩ := ih w' (fun i => by
        have := hw' i; have := hw i
        split_ifs at * with h
        · subst h; omega
        · omega) (by
        have h1 : ∑ i, (w i - 1) = ∑ i, (w' i - 1) + ∑ i, if i = i₀ then 1 else 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          have := hw' i
          split_ifs at * with h
          · subst h; omega
          · omega
        simp at h1
        omega)
    obtain ⟨k, hk⟩ : ∃ k, ρ k = i₀ := by
      have := hw' i₀
      simp only [if_true] at this
      obtain ⟨k, hk⟩ := Finset.card_pos.1 (show 0 < (Finset.univ.filter fun k => ρ k = i₀).card by
        rw [hcard]; omega)
      exact ⟨k, (Finset.mem_filter.1 hk).2⟩
    obtain ⟨C, Φ, hΦ, hfix, hC, himg, -, h, hH⟩ := hG.exists_pushOff k
    have hnew : ∀ m, m = (⟨0, hC ▸ one_pos⟩ : Fin C.numCurves) := fun m => Fin.ext (by omega)
    set z : Fin C.numCurves := ⟨0, hC ▸ one_pos⟩
    have hCimg : C.image = C.component z :=
      (iUnion_subset fun m => (hnew m ▸ le_rfl)).antisymm (subset_iUnion C.component z)
    have hold : ∀ l, h.union.component (Fin.castAdd _ l) = G.component l := fun l => by
      simp [CurveDiagram.component, CurveDiagram.IsInGeneralPosition.union]
    have hcopy : h.union.component (Fin.natAdd _ z) = C.component z := by
      simp [CurveDiagram.component, CurveDiagram.IsInGeneralPosition.union]
    have hmove : ∀ l, l ≠ k → Φ l 1 '' paramDomain (G.isArc l) = G.component l :=
      fun l hl => (hfix l hl 1).image_eq
    refine ⟨h.union, Fin.addCases ρ fun _ => i₀, hH, fun l => ?_, fun i => ?_, fun f hf => ?_⟩
    · induction l using Fin.addCases with
      | left l =>
        simp only [Fin.addCases_left]
        exact Relation.EqvGen.trans _ _ _
          (CurveDiagram.IsIsotopic.of_image_eq (((CurveDiagram.image_single (G := h.union) _).trans
            (hold l)).trans (CurveDiagram.image_single l).symm))
          (hsing l)
      | right l =>
        simp only [Fin.addCases_right]
        rw [← hk]
        refine Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _
          (CurveDiagram.single_isIsotopic_select k) (hΦ.select_isIsotopic _ _ ?_))) (hsing k)
        refine Eq.trans ?_ (CurveDiagram.image_single (G := h.union) _).symm
        rw [hnew l, hcopy, ← hCimg, himg, iUnion_const]
    · rw [← hw', ← hcard, Finset.card_filter, Finset.card_filter]
      change ∑ a : Fin (G.numCurves + C.numCurves), (if Fin.addCases ρ (fun _ => i₀) a = i then 1
        else 0) = _
      rw [Fin.sum_univ_add]
      simp [hC, eq_comm]
    · by_cases hC' : ∀ i, ∃ l, f i = Fin.castAdd _ l
      · choose g hg using hC'
        have hgl : Function.LeftInverse ρ g := fun i => by simpa [hg] using hf i
        refine Relation.EqvGen.trans _ _ _ (CurveDiagram.IsIsotopic.of_image_eq ?_) (hsel g hgl)
        simp only [CurveDiagram.image_select, hg, hold]
      · push Not at hC'
        obtain ⟨j, hj⟩ := hC'
        have hfj : f j = Fin.natAdd _ z := by
          induction h' : f j using Fin.addCases with
          | left l => exact absurd h' (hj l)
          | right l => rw [hnew l]
        have hji : j = i₀ := by simpa [hfj] using (hf j).symm
        subst hji
        have hother : ∀ i, i ≠ j → ∃ l, f i = Fin.castAdd _ l ∧ ρ l = i := fun i hi => by
          induction h' : f i using Fin.addCases with
          | left l => exact ⟨l, rfl, by simpa [h'] using hf i⟩
          | right l => exact absurd (by simpa [h'] using (hf i).symm) hi
        choose g hg hgρ using hother
        let g' : Fin μ.numCurves → Fin G.numCurves := fun i => if hi : i = j then k else g i hi
        have hgl : Function.LeftInverse ρ g' := fun i => by
          by_cases hi : i = j
          · simp [g', hi, hk]
          · simp [g', hi, hgρ]
        refine Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _
          (hΦ.select_isIsotopic g' hgl.injective ?_)) (hsel g' hgl)
        rw [CurveDiagram.image_select]
        refine iUnion_congr fun i => ?_
        by_cases hi : i = j
        · simp only [g', hi, dite_true, hfj, hcopy, ← hCimg, himg]
        · have hne : g i hi ≠ k := fun e => hi ((hgρ i hi).symm.trans (e ▸ hk))
          simp only [g', hi, dite_false, hg i hi, hold, hmove _ hne]

end IntegerLamination

end Canon.MarkedSurface

end
