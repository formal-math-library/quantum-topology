import Canon.Topology.Homotopy.HomotopyGroup.Relative.Sanity

universe u
noncomputable section
open Metric ContinuousMap

namespace RelHomotopyGroup.SMulRel.Regime.Sanity

open TopologicalSpace

/-- The closed disk `Dⁿ` is compact.

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Theorem 6.63.
See more: Friedl, Algebraic topology I-VI, Theorem 2.20 and examples.
Catalogue: ht-thm-1a-acts-on-the-homotopy-groups-of-a-pair-equivariantly-with. -/
theorem compactSpace_disk (n : ℕ) : CompactSpace (EuclideanSpace.closedUnitDisk n) :=
  isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)

attribute [local instance] compactSpace_disk

/-- A map from a compact Hausdorff `K : Type` that is continuous into `X` is continuous into `k(X)`,
Mathlib's `TopologicalSpace.compactlyGenerated`.

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Theorem 6.63.
See more: Friedl, Algebraic topology I-VI, Theorem 2.20 and examples.
Catalogue: ht-thm-1a-acts-on-the-homotopy-groups-of-a-pair-equivariantly-with. -/
theorem continuous_kify {X : Type u} [TopologicalSpace X] {K : Type} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] {f : K → X} (hf : Continuous f) :
    @Continuous K X _ (compactlyGenerated.{0} X) f := by
  let S : CompHaus.{0} := CompHaus.of K
  let g : C(S, X) := ⟨f, hf⟩
  rw [continuous_iff_coinduced_le]
  have h1 : f = (fun p : (Σ i : (S : CompHaus.{0}) × C(S, X), i.fst) => p.1.2 p.2) ∘
      Sigma.mk (⟨S, g⟩ : (S : CompHaus.{0}) × C(S, X)) := rfl
  rw [h1, ← coinduced_compose]
  exact coinduced_mono continuous_sigmaMk.coinduced_le

/-- The identity `k(X) → X` is continuous.

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Theorem 6.63.
See more: Friedl, Algebraic topology I-VI, Theorem 2.20 and examples.
Catalogue: ht-thm-1a-acts-on-the-homotopy-groups-of-a-pair-equivariantly-with. -/
theorem continuous_unkify {X : Type u} [t : TopologicalSpace X] :
    @Continuous X X (compactlyGenerated.{0} X) t (id : X → X) := by
  rw [continuous_iff_coinduced_le]
  simp only [compactlyGenerated, coinduced_id]
  rw [← continuous_iff_coinduced_le]
  exact continuous_sigma fun i => i.2.continuous

section Push

variable {n : ℕ} [NeZero n] {X Y : Type u} [tX : TopologicalSpace X] [tY : TopologicalSpace Y]
  (e : Y → X)
  (he : ∀ (K : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K] (g : K → Y),
    Continuous g → Continuous (e ∘ g))
  {B : Set Y} {A : Set X} (hAB : ∀ y, y ∈ B → e y ∈ A) {b : B} {a : A} (hab : e b = a)

/-- A map `e : Y → X` continuous on compacta carries maps `K → Y` from a compact Hausdorff `K`
to maps `K → X`.

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Theorem 6.63.
See more: Friedl, Algebraic topology I-VI, Theorem 2.20 and examples.
Catalogue: ht-thm-1a-acts-on-the-homotopy-groups-of-a-pair-equivariantly-with. -/
def pushC {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K] (g : C(K, Y)) :
    C(K, X) :=
  ⟨e ∘ g, he K g g.continuous⟩

/--
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Theorem 6.63.
See more: Friedl, Algebraic topology I-VI, Theorem 2.20 and examples.
Catalogue: ht-thm-1a-acts-on-the-homotopy-groups-of-a-pair-equivariantly-with. -/
def pushSub {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K] (g : C(K, B)) :
    C(K, A) :=
  ⟨fun k => ⟨e (g k), hAB _ (g k).2⟩,
    (he K (fun k => (g k : Y)) (continuous_subtype_val.comp g.continuous)).subtype_mk _⟩

/-- The loop `e ∘ l` in `A` at `a` of a loop `l` in `B` at `b`.

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Theorem 6.63.
See more: Friedl, Algebraic topology I-VI, Theorem 2.20 and examples.
Catalogue: ht-thm-1a-acts-on-the-homotopy-groups-of-a-pair-equivariantly-with. -/
def pushPath (l : Path b b) : Path a a where
  toContinuousMap := pushSub e he hAB l.toContinuousMap
  source' := Subtype.ext (by simp [pushSub, hab])
  target' := Subtype.ext (by simp [pushSub, hab])

/-- The map of triples `e ∘ f : (Dⁿ, Sⁿ⁻¹, p) → (X, A, a)` of a map of triples
`f : (Dⁿ, Sⁿ⁻¹, p) → (Y, B, b)`.

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Theorem 6.63.
See more: Friedl, Algebraic topology I-VI, Theorem 2.20 and examples.
Catalogue: ht-thm-1a-acts-on-the-homotopy-groups-of-a-pair-equivariantly-with. -/
def pushPair (f : {f : C(EuclideanSpace.closedUnitDisk n, Y) // IsPairMap n B b f}) :
    {f : C(EuclideanSpace.closedUnitDisk n, X) // IsPairMap n A a f} :=
  ⟨pushC e he f.1, by simp [pushC, f.2.1, hab], fun z hz => hAB _ (f.2.2 z hz)⟩

/-- The homotopy `e ∘ H` of a homotopy `H` of maps from a compact Hausdorff space.

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Theorem 6.63.
See more: Friedl, Algebraic topology I-VI, Theorem 2.20 and examples.
Catalogue: ht-thm-1a-acts-on-the-homotopy-groups-of-a-pair-equivariantly-with. -/
def pushHomotopy {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    {f₀ f₁ : C(K, Y)} (H : Homotopy f₀ f₁) :
    Homotopy (pushC e he f₀) (pushC e he f₁) where
  toFun := e ∘ H
  continuous_toFun := he _ H H.continuous
  map_zero_left := fun x => by simp [pushC]
  map_one_left := fun x => by simp [pushC]

/-- Equal classes in `πₙ(Y, B, b)` have equal images in `πₙ(X, A, a)` under `e`.

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Theorem 6.63.
See more: Friedl, Algebraic topology I-VI, Theorem 2.20 and examples.
Catalogue: ht-thm-1a-acts-on-the-homotopy-groups-of-a-pair-equivariantly-with. -/
theorem mk_pushPair_eq {f g : {f : C(EuclideanSpace.closedUnitDisk n, Y) // IsPairMap n B b f}}
    (h : (Quot.mk _ f : RelHomotopyGroup n B b) = Quot.mk _ g) :
    (Quot.mk _ (pushPair e he hAB hab f) : RelHomotopyGroup n A a) =
      Quot.mk _ (pushPair e he hAB hab g) := by
  obtain ⟨G⟩ := RelHomotopyGroup.Sanity.exact h
  exact Quot.sound ⟨{ toHomotopy := pushHomotopy e he G.toHomotopy
                      prop' := fun t => ⟨by
                          simpa [pushHomotopy, pushC, hab] using congrArg e (G.prop' t).1,
                        fun z hz => hAB _ ((G.prop' t).2 z hz)⟩ }⟩

/-- Naturality of the graph under a map `e` that is continuous on compacta and sends `B` into `A`
and `b` to `a`: `[l] · [f] = [g]` in `πₙ(Y, B, b)` gives `[e ∘ l] · [e ∘ f] = [e ∘ g]` in
`πₙ(X, A, a)`.

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Theorem 6.63.
See more: Friedl, Algebraic topology I-VI, Theorem 2.20 and examples.
Catalogue: ht-thm-1a-acts-on-the-homotopy-groups-of-a-pair-equivariantly-with. -/
theorem smulRel_push (f g : {f : C(EuclideanSpace.closedUnitDisk n, Y) // IsPairMap n B b f})
    (l : Path b b)
    (h : SMulRel (FundamentalGroup.Concat.mk l) (Quot.mk _ f) (Quot.mk _ g)) :
    SMulRel (FundamentalGroup.Concat.mk (pushPath e he hAB hab l))
      (Quot.mk _ (pushPair e he hAB hab f)) (Quot.mk _ (pushPair e he hAB hab g)) := by
  have homotopic : ∀ {l₀ l₁ : Path b b}, l₀.Homotopic l₁ →
      (pushPath e he hAB hab l₀).Homotopic (pushPath e he hAB hab l₁) := fun ⟨F⟩ =>
    ⟨{ toContinuousMap := pushSub e he hAB F.toContinuousMap
       map_zero_left := fun s => Subtype.ext (by simp [pushSub, pushPath])
       map_one_left := fun s => Subtype.ext (by simp [pushSub, pushPath])
       prop' := fun t s hs =>
         Subtype.ext (congrArg (fun y : B => e (y : Y)) (F.prop' t s hs)) }⟩
  have mkiff : ∀ {Z : Type u} [TopologicalSpace Z] {z : Z} (p q : Path z z),
      FundamentalGroup.Concat.mk p = FundamentalGroup.Concat.mk q ↔ p.Homotopic q := by
    intro Z _ z p q
    rw [← Path.Homotopic.Quotient.eq]
    exact MulOpposite.op_inj
  obtain ⟨f₀, g₀, hf₀, hg₀, H, l₀, hl₀, hH⟩ := h
  exact ⟨pushPair e he hAB hab f₀, pushPair e he hAB hab g₀, mk_pushPair_eq e he hAB hab hf₀,
    mk_pushPair_eq e he hAB hab hg₀,
    { toHomotopy := pushHomotopy e he H.toHomotopy
      prop' := fun t z hz => hAB _ (H.prop' t z hz) }, pushPath e he hAB hab l₀,
    (mkiff _ _).2 (homotopic ((mkiff _ _).1 hl₀)), fun t => congrArg e (hH t)⟩

end Push

/-- Davis–Kirk's recipe both ways (Theorem 6.63, proof): `α · c = d` here iff
some representatives `f` of `c` and `g` of `d` are joined by a homotopy `F` from `f` to `g`
through maps sending `Sⁿ⁻¹` into `A`, along which `p` traces a loop of class `α⁻¹`; that is,
iff Davis–Kirk's `α⁻¹ · c = d` (`F(x, 0) = f(x)`, `[F(−, 1)] = d`). It binds no hypothesis on the
space: it
holds on every space, so in particular on the compactly generated spaces that Davis–Kirk assume
from §6.1 on. Not shown here: that such an `F` exists for every `α` and `c`, and that
the class of `F(−, 1)` depends only on `α` and `c`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Theorem 6.63.
See more: Friedl, Algebraic topology I-VI, Theorem 2.20 and examples.
Catalogue: ht-thm-1a-acts-on-the-homotopy-groups-of-a-pair-equivariantly-with. -/
theorem iff_davisKirk {n : ℕ} [NeZero n] {X : Type u} [TopologicalSpace X] {A : Set X} {a : A}
    (α : FundamentalGroup.Concat A a) (c d : RelHomotopyGroup n A a) :
    SMulRel α c d ↔ ∃ f g : {f // IsPairMap n A a f}, Quot.mk _ f = c ∧ Quot.mk _ g = d ∧
      ∃ (F : HomotopyWith f.1 g.1 fun h => ∀ z : EuclideanSpace.closedUnitDisk n,
          ‖(z : EuclideanSpace ℝ (Fin n))‖ = 1 → h z ∈ A) (l : Path a a),
        FundamentalGroup.Concat.mk l = α⁻¹ ∧
          ∀ t, F (t, ⟨EuclideanSpace.single 0 1, RelHomotopyGroup.Sanity.single_mem⟩) = l t := by
  rw [RelHomotopyGroup.SMulRel.Direction.Sanity.iff_inv α c d]
  constructor
  · rintro ⟨g, f, hg, hf, F, l, hl, hF⟩
    exact ⟨f, g, hf, hg, F, l, hl, hF⟩
  · rintro ⟨f, g, hf, hg, F, l, hl, hF⟩
    exact ⟨g, f, hg, hf, F, l, hl, hF⟩

/-- Probe off the regime (Davis–Kirk, on their convention of working with the compactly
generated space `k(X)`; Theorem 6.63). For every space `X`, compactly generated or not,
maps of triples into `X` and into `k(X)` (Mathlib's `compactlyGenerated`, `A` with the subspace
topology of `k(X)`) are the same functions. Only one direction of this is stated here: a map into
`X` read as the same map into `k(X)`. The converse, by `continuous_unkify`, is not a stated
clause. Two such maps have the same class over `X` iff over `k(X)`, and `[l] · [f] = [g]` over
`X` iff over `k(X)`. So on a space outside the regime, the relation in Lean is the one that
Davis–Kirk's convention puts there. This reading takes `compactlyGenerated.{0} X` to be their
`k(X)`, and lets `A` keep this topology.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Theorem 6.63.
See more: Friedl, Algebraic topology I-VI, Theorem 2.20 and examples.
Catalogue: ht-thm-1a-acts-on-the-homotopy-groups-of-a-pair-equivariantly-with. -/
theorem smulRel_iff_compactlyGenerated {n : ℕ} [NeZero n] {X : Type u} [t : TopologicalSpace X]
    {A : Set X} {a : A} (f g : {f : C(EuclideanSpace.closedUnitDisk n, X) // IsPairMap n A a f})
    (l : Path a a) :
    ((Quot.mk _ f : RelHomotopyGroup n A a) = Quot.mk _ g ↔
      (Quot.mk _ (pushPair (X := X) (Y := X) (tX := compactlyGenerated.{0} X) id
          (fun _ _ _ _ _ hg => continuous_kify hg) (fun _ h => h) rfl f) :
          @RelHomotopyGroup n _ X (compactlyGenerated.{0} X) A a) =
        Quot.mk _ (pushPair (X := X) (Y := X) (tX := compactlyGenerated.{0} X) id
          (fun _ _ _ _ _ hg => continuous_kify hg) (fun _ h => h) rfl g)) ∧
    (SMulRel (FundamentalGroup.Concat.mk l) (Quot.mk _ f) (Quot.mk _ g) ↔
      @SMulRel n _ X (compactlyGenerated.{0} X) A a
        (@FundamentalGroup.Concat.mk A
          (@instTopologicalSpaceSubtype X (· ∈ A) (compactlyGenerated.{0} X)) a
          (pushPath (X := X) (Y := X) (tX := compactlyGenerated.{0} X) id
            (fun _ _ _ _ _ hg => continuous_kify hg) (fun _ h => h) rfl l))
        (Quot.mk _ (pushPair (X := X) (Y := X) (tX := compactlyGenerated.{0} X) id
          (fun _ _ _ _ _ hg => continuous_kify hg) (fun _ h => h) rfl f))
        (Quot.mk _ (pushPair (X := X) (Y := X) (tX := compactlyGenerated.{0} X) id
          (fun _ _ _ _ _ hg => continuous_kify hg) (fun _ h => h) rfl g))) :=
  ⟨⟨mk_pushPair_eq (X := X) (Y := X) (tX := compactlyGenerated.{0} X) id
      (fun _ _ _ _ _ hg => continuous_kify hg) (fun _ h => h) rfl,
    mk_pushPair_eq (X := X) (Y := X) (tY := compactlyGenerated.{0} X) (tX := t) id
      (fun _ _ _ _ _ hg => continuous_le_rng (continuous_id_iff_le.1 continuous_unkify) hg)
      (fun _ h => h) rfl⟩,
  ⟨smulRel_push (X := X) (Y := X) (tX := compactlyGenerated.{0} X) id
      (fun _ _ _ _ _ hg => continuous_kify hg) (fun _ h => h) rfl f g l,
    smulRel_push (X := X) (Y := X) (tY := compactlyGenerated.{0} X) (tX := t) id
      (fun _ _ _ _ _ hg => continuous_le_rng (continuous_id_iff_le.1 continuous_unkify) hg)
      (fun _ h => h) rfl _ _ _⟩⟩

end RelHomotopyGroup.SMulRel.Regime.Sanity

end
