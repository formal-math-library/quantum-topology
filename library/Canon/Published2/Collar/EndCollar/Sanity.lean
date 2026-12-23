/-
Tests for collars of ends and for gluing along them.
-/
import Canon.Bordism.Basic
import Canon.Lemmas.Links2.Collar.GluedSpace
import Canon.Lemmas.Links2.CollarGluing.Basic
import Canon.Lemmas.Manifold.CollarTwist
import Canon.Lemmas.Manifold.HalfLineProd
import Canon.Lemmas.Manifold.LocalDiffeomorphCodRestrict
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Skein.CollarAction
import Canon.Lemmas.WRT.SphereSplitting
import Canon.Manifold.BicollarSide
import Canon.Published2.Collar.EndCollar

/-!
# Tests for collars of ends and for gluing along them

The polar coordinates of space and the collar of the boundary of a bordism are collars of ends; a
collar of an end leaves every compact set.  The 3-sphere is glued from two balls, and every manifold
is glued from the two sides of a separating hypersurface, in particular one that is glued from two
manifolds with boundary as in `Published2.CollarGluing`.  A glued manifold exists, is unique, is
Hausdorff with its pieces, and is compact exactly when they are compact up to their collars.
-/

namespace Published2.Collar.EndCollarSanity

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

section General

variable {E H E₁ H₁ E₂ H₂ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E₁ H₁} {J' : ModelWithCorners ℝ E₂ H₂}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H₁ F] [IsManifold J ∞ F]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H₂ G] [IsManifold J' ∞ G]
  {A : Type*} [TopologicalSpace A] [ChartedSpace H A] [IsManifold I ∞ A]
  {B : Type*} [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M']

/-! ### Collars of ends -/

/-- The collars of ends that preserve orientation are the end collars of the skein theory of
3-manifolds with boundary. -/
theorem isCollarOfEnd_iff_isEndCollar [FiniteDimensional ℝ E₁] {oF : Manifold.Orientation J F}
    {oA : Manifold.Orientation I A} {c : F × ℝ → A} :
    Skein.IsCollarOfEnd oF oA c ↔
      IsEndCollar J I c ∧ (Skein.thickenedOrientation oF).Preserves oA c :=
  isCollarOfEnd_iff

/-- A collar of an end leaves every compact set. -/
theorem exists_height_bound {c : F × ℝ → A} (h : IsEndCollar J I c) {K : Set A}
    (hK : IsCompact K) : ∃ T : ℝ, ∀ p t, c (p, t) ∈ K → t ≤ T :=
  h.exists_height_bound hK

/-- A compact manifold has no end at which a boundary piece is missing. -/
theorem not_isEndCollar_of_compactSpace [CompactSpace A] [Nonempty F] (c : F × ℝ → A) :
    ¬ IsEndCollar J I c := by
  intro h
  obtain ⟨p⟩ := ‹Nonempty F›
  obtain ⟨T, hT⟩ := h.exists_height_bound isCompact_univ
  linarith [hT p (T + 1) (mem_univ _)]

/-- **A manifold with boundary.**  The collar of the outgoing boundary of a bordism, with the
boundary at the height `∞`, is a collar of an end of what is left when this boundary is taken
away. -/
theorem exists_isEndCollar_outCollar {m : ℕ} {N N' : BordismB.ClosedOrientedManifold m}
    (W : BordismB N N') (U : TopologicalSpace.Opens W.carrier)
    (hU : (U : Set W.carrier) = (W.outCollar '' {p | p.1.1 0 = 0})ᶜ) :
    ∃ c : N'.carrier × ℝ → U, IsEndCollar (𝓡 m) (𝓡∂ (m + 1)) c ∧ ∀ p t,
      (c (p, t) : W.carrier) = W.outCollar (Manifold.halfLineMk (Real.exp (-t)), p) := by
  have hcoord : ∀ t : ℝ, Manifold.halfLineCoord (Manifold.halfLineMk (Real.exp (-t))) =
      Real.exp (-t) := fun t => Manifold.halfLineCoord_mk_of_nonneg (Real.exp_pos _).le
  have hd : IsLocalDiffeomorph ((𝓡 m).prod 𝓘(ℝ, ℝ)) (𝓡∂ (m + 1)) ∞ fun q : N'.carrier × ℝ =>
      W.outCollar (Manifold.halfLineMk (Real.exp (-q.2)), q.1) := fun q => by
    have h1 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) ((𝓡∂ 1).prod (𝓡 m)) ∞
        (fun p : ℝ × N'.carrier => (Manifold.halfLineMk (Real.exp (-(id p.1))), p.2)) q.swap :=
      Manifold.isRealCoord_real.isLocalDiffeomorphAt_prod Manifold.isRealCoord_halfLine isOpen_univ
        isOpen_Ioi (φ := fun t => Real.exp (-t)) (ψ := fun s => -Real.log s)
        (Real.contDiff_exp.comp contDiff_neg).contDiffOn
        (fun s hs => (Real.contDiffAt_log.2 (ne_of_gt hs)).neg.contDiffWithinAt)
        (fun t _ _ => ⟨Real.exp_pos _, (Real.exp_pos _).le⟩) (fun s _ _ => ⟨mem_univ _, mem_univ _⟩)
        (fun t _ _ => by simp) (fun s hs _ => by simp [Real.exp_log hs]) (mem_univ _)
    exact ((Diffeomorph.prodComm (𝓡 m) 𝓘(ℝ, ℝ) N'.carrier ℝ ∞).isLocalDiffeomorph q).comp _ _
      (h1.comp _ _ (W.isLocalDiffeomorph_outCollar _))
  have hne : ∀ q : N'.carrier × ℝ,
      W.outCollar (Manifold.halfLineMk (Real.exp (-q.2)), q.1) ∈ U := fun q => by
    rw [← SetLike.mem_coe, hU]
    rintro ⟨p, hp, hpq⟩
    rw [W.injective_outCollar hpq] at hp
    exact (Real.exp_pos (-q.2)).ne' ((hcoord q.2).symm.trans hp)
  refine ⟨fun q => ⟨_, hne q⟩, ⟨Manifold.isLocalDiffeomorph_codRestrict_opens hd U hne, ?_, ?_⟩,
    fun _ _ => rfl⟩
  · intro q q' hq
    obtain ⟨h1, h2⟩ := Prod.mk.inj (W.injective_outCollar (congrArg Subtype.val hq))
    have h3 := congrArg Manifold.halfLineCoord h1
    rw [hcoord, hcoord] at h3
    exact Prod.ext h2 (neg_injective (Real.exp_injective h3))
  · have hK : IsClosed (W.outCollar '' ({u | Manifold.halfLineCoord u ≤ 1} ×ˢ univ)) :=
      (((Manifold.isCompact_halfLineCoord_le 1).prod isCompact_univ).image
        W.isLocalDiffeomorph_outCollar.contMDiff.continuous).isClosed
    convert hK.preimage (continuous_subtype_val (p := fun x => x ∈ U)) using 1
    ext ⟨x, hx⟩
    constructor
    · rintro ⟨⟨p, t⟩, ht, hpt⟩
      rw [← hpt]
      refine ⟨_, ⟨?_, mem_univ _⟩, rfl⟩
      rw [mem_ofPred_eq, hcoord]
      exact Real.exp_le_one_iff.2 (neg_nonpos.2 ht)
    · rintro ⟨⟨u, p⟩, ⟨hu, -⟩, rfl⟩
      have hu0 : 0 < Manifold.halfLineCoord u := by
        refine (Manifold.halfLineCoord_nonneg u).lt_of_ne fun h0 => ?_
        rw [← SetLike.mem_coe, hU] at hx
        exact hx ⟨(u, p), h0.symm, rfl⟩
      refine ⟨(p, -Real.log (Manifold.halfLineCoord u)), ?_, Subtype.ext ?_⟩
      · exact neg_nonneg.2 (Real.log_nonpos hu0.le hu)
      · change W.outCollar (Manifold.halfLineMk (Real.exp (- -Real.log _)), p) = _
        rw [neg_neg, Real.exp_log hu0, Manifold.halfLineMk_coord]

/-! ### Gluing -/

/-- **A separating hypersurface.**  Let a hypersurface of `M` bound the open region `V` on its
negative side.  Then `M` is glued from the two sides, each prolonged by the bicollar of the
hypersurface. -/
theorem exists_isGluing_of_isBicollarBounding {C : F × ℝ → M} {V : Set M}
    (h : Manifold.IsBicollarBounding J I C V) :
    ∃ (U U' : TopologicalSpace.Opens M) (a : F × ℝ → U) (b : F × ℝ → U'),
      (U : Set M) = V ∪ range C ∧ (U' : Set M) = (closure V)ᶜ ∪ range C ∧
      (∀ p t, (a (p, t) : M) = C (p, t)) ∧ (∀ p t, (b (p, t) : M) = C (p, -t)) ∧
      IsGluing I a b (Diffeomorph.refl J F ∞) (Subtype.val : U → M) (Subtype.val : U' → M) := by
  obtain ⟨hC, hinj, hV, hfr, hmem⟩ := h
  have hcl : closure V = V ∪ C '' (univ ×ˢ {0}) := by rw [closure_eq_self_union_frontier, hfr]
  have hmem' : ∀ p t, C (p, t) ∈ closure V ↔ t ≤ 0 := fun p t => by
    rw [hcl, mem_union, hmem, le_iff_lt_or_eq]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨⟨q, s⟩, ⟨-, hs⟩, hq⟩
      exact (congrArg Prod.snd (hinj hq)).symm.trans hs
    · rintro rfl
      exact ⟨(p, 0), ⟨mem_univ _, rfl⟩, rfl⟩
  have hneg : IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) I ∞ fun q : F × ℝ => C (q.1, -q.2) := fun q =>
    ((Diffeomorph.refl J F ∞).prodCongr
      (ContinuousLinearEquiv.neg ℝ (M := ℝ)).toDiffeomorph).isLocalDiffeomorph q |>.comp I M (hC _)
  let U : TopologicalSpace.Opens M := ⟨V ∪ range C, hV.union hC.isOpenMap.isOpen_range⟩
  let U' : TopologicalSpace.Opens M :=
    ⟨(closure V)ᶜ ∪ range C, isClosed_closure.isOpen_compl.union hC.isOpenMap.isOpen_range⟩
  have ha : ∀ q, C q ∈ U := fun q => Or.inr ⟨q, rfl⟩
  have hb : ∀ q : F × ℝ, C (q.1, -q.2) ∈ U' := fun q => Or.inr ⟨_, rfl⟩
  refine ⟨U, U', fun q => ⟨C q, ha q⟩, fun q => ⟨C (q.1, -q.2), hb q⟩, rfl, rfl, fun _ _ => rfl,
    fun _ _ => rfl, ⟨Manifold.isLocalDiffeomorph_codRestrict_opens hC U ha, ?_, ?_⟩,
    ⟨Manifold.isLocalDiffeomorph_codRestrict_opens hneg U' hb, ?_, ?_⟩,
    Manifold.isLocalDiffeomorph_subtype_val U, Manifold.isLocalDiffeomorph_subtype_val U',
    Subtype.val_injective, Subtype.val_injective, ?_, ?_⟩
  · exact fun q q' hq => hinj (congrArg Subtype.val hq)
  · convert hV.isClosed_compl.preimage (continuous_subtype_val (p := fun x => x ∈ U)) using 1
    ext ⟨x, hx⟩
    constructor
    · rintro ⟨⟨p, t⟩, ht, hpt⟩
      rw [← hpt]
      exact fun hp => ((hmem p t).1 hp).not_ge ht
    · intro hx'
      obtain ⟨⟨p, t⟩, rfl⟩ := hx.resolve_left hx'
      exact ⟨(p, t), not_lt.1 fun ht => hx' ((hmem p t).2 ht), rfl⟩
  · intro q q' hq
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hinj (congrArg Subtype.val hq))
    exact Prod.ext h1 (neg_injective h2)
  · convert isClosed_closure.preimage (continuous_subtype_val (p := fun x => x ∈ U')) using 1
    ext ⟨x, hx⟩
    constructor
    · rintro ⟨⟨p, t⟩, ht, hpt⟩
      rw [← hpt]
      exact (hmem' _ _).2 (neg_nonpos.2 ht)
    · intro hx'
      obtain ⟨⟨p, t⟩, rfl⟩ := hx.resolve_left fun h => h hx'
      exact ⟨(p, -t), neg_nonneg.2 ((hmem' p t).1 hx'), Subtype.ext (by simp)⟩
  · rw [Subtype.range_val, Subtype.range_val, eq_univ_iff_forall]
    intro x
    by_cases hx : x ∈ closure V
    · rw [hcl] at hx
      exact Or.inl (hx.imp id fun h => image_subset_range _ _ h)
    · exact Or.inr (Or.inl hx)
  · rintro ⟨x, hx⟩ ⟨y, hy⟩
    constructor
    · rintro rfl
      have hxC : x ∈ range C := by
        by_contra hxC
        exact hy.resolve_right hxC (subset_closure (hx.resolve_right hxC))
      obtain ⟨⟨p, t⟩, rfl⟩ := hxC
      exact ⟨p, t, rfl, Subtype.ext (by simp)⟩
    · rintro ⟨p, t, hpx, hpy⟩
      have h1 : C (p, t) = x := congrArg Subtype.val hpx
      have h2 : C (p, - -t) = y := congrArg Subtype.val hpy
      rw [neg_neg] at h2
      exact h1.symm.trans h2

/-- **Closed collars.**  A manifold glued from two manifolds `X` and `X'` that contain the boundary
piece `F`, with collars `F × [0, ∞)`, is glued from the two sides in the present sense, each
prolonged by the collar of the other one. -/
theorem exists_isGluing_collarGluing {X X' : Type*} [TopologicalSpace X] [ChartedSpace H X]
    [IsManifold I ∞ X] [TopologicalSpace X'] [ChartedSpace H X'] [IsManifold I ∞ X']
    (c : CollarGluing I J X X' F) :
    ∃ (U U' : TopologicalSpace.Opens c.Space) (a : F × ℝ → U) (b : F × ℝ → U'),
      (U : Set c.Space) = range c.inl ∪ range c.bicollar ∧
      (U' : Set c.Space) = range c.inr ∪ range c.bicollar ∧
      (∀ p t, (a (p, t) : c.Space) = c.bicollar (t, p)) ∧
      (∀ p t, (b (p, t) : c.Space) = c.bicollar (-t, p)) ∧
      IsGluing I a b (Diffeomorph.refl J F ∞) (Subtype.val : U → c.Space)
        (Subtype.val : U' → c.Space) := by
  let C : F × ℝ → c.Space := fun q => c.bicollar (q.2, q.1)
  let V : Set c.Space := c.inl '' (range fun y => c.left (0, y))ᶜ
  have hC : range C = range c.bicollar := (Equiv.prodComm F ℝ).surjective.range_comp c.bicollar
  have hinj : Injective c.bicollar := c.isOpenEmbedding_bicollar.injective
  have hseam : ∀ y, c.inl (c.left (0, y)) = C (y, 0) := fun y => (c.bicollar_zero y).symm
  have hmem : ∀ p t, C (p, t) ∈ V ↔ t < 0 := by
    intro p t
    constructor
    · rintro ⟨x, hx, hxt⟩
      refine (c.inl_eq_bicollar_iff.1 hxt).1.lt_of_ne ?_
      rintro rfl
      exact hx ⟨p, c.injective_inl ((hseam p).trans hxt.symm)⟩
    · intro ht
      refine ⟨_, ?_, (c.bicollar_of_nonpos ht.le p).symm⟩
      rintro ⟨y, hy⟩
      have h := (hseam y).symm.trans ((congrArg c.inl hy).trans (c.bicollar_of_nonpos ht.le p).symm)
      exact ht.ne' (congrArg Prod.fst (hinj h))
  have hV : IsOpen V := c.isOpen_image_inl c.isClosed_left.isOpen_compl fun y hy => hy ⟨y, rfl⟩
  have hcl : closure V = range c.inl := by
    refine subset_antisymm (closure_minimal (image_subset_range _ _)
      c.isClosedEmbedding_inl.isClosed_range) ?_
    rintro _ ⟨x, rfl⟩
    by_cases hx : x ∈ range fun y => c.left (0, y)
    · obtain ⟨y, rfl⟩ := hx
      have h : Continuous fun t : ℝ => C (y, t) :=
        c.isOpenEmbedding_bicollar.continuous.comp (by fun_prop)
      change c.inl (c.left (0, y)) ∈ _
      rw [hseam]
      exact map_mem_closure (f := fun t : ℝ => C (y, t)) (s := Iio 0) h
        (by rw [closure_Iio]; exact self_mem_Iic) fun t ht => (hmem y t).2 ht
    · exact subset_closure ⟨x, hx, rfl⟩
  have hfr : frontier V = C '' (univ ×ˢ {0}) := by
    rw [hV.frontier_eq, hcl]
    ext z
    constructor
    · rintro ⟨⟨x, rfl⟩, hx⟩
      obtain ⟨y, rfl⟩ : x ∈ range fun y => c.left (0, y) := by_contra fun h => hx ⟨x, h, rfl⟩
      exact ⟨(y, 0), ⟨mem_univ _, rfl⟩, (hseam y).symm⟩
    · rintro ⟨⟨y, t⟩, ⟨-, rfl⟩, rfl⟩
      exact ⟨⟨_, hseam y⟩, fun h => lt_irrefl _ ((hmem y 0).1 h)⟩
  have hloc : IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) I ∞ C := fun q =>
    ((Diffeomorph.prodComm J 𝓘(ℝ, ℝ) F ℝ ∞).isLocalDiffeomorph q).comp I c.Space
      (c.isLocalDiffeomorph_bicollar _)
  obtain ⟨U, U', a, b, hU, hU', ha, hb, h⟩ := exists_isGluing_of_isBicollarBounding
    (J := J) (I := I) (C := C) (V := V)
    ⟨hloc, hinj.comp (Equiv.prodComm F ℝ).injective, hV, hfr, hmem⟩
  refine ⟨U, U', a, b, ?_, ?_, ha, hb, h⟩
  · rw [hU, hC]
    refine subset_antisymm (union_subset_union_left _ (image_subset_range _ _)) ?_
    rintro z (⟨x, rfl⟩ | hz)
    · by_cases hx : x ∈ range fun y => c.left (0, y)
      · obtain ⟨y, rfl⟩ := hx
        exact Or.inr ⟨(0, y), c.bicollar_zero y⟩
      · exact Or.inl ⟨x, hx, rfl⟩
    · exact Or.inr hz
  · rw [hU', hC, hcl]
    ext z
    constructor
    · rintro (hz | hz)
      · obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := c.exists_inl_or_inr z
        exacts [absurd ⟨x, rfl⟩ hz, Or.inl ⟨x, rfl⟩]
      · exact Or.inr hz
    · rintro (⟨x, rfl⟩ | hz)
      · by_cases hx : c.inr x ∈ range c.inl
        · obtain ⟨x', hx'⟩ := hx
          obtain ⟨y, rfl, rfl⟩ := c.inl_eq_inr_iff.1 hx'
          exact Or.inr ⟨(0, y), (c.bicollar_zero y).trans hx'⟩
        · exact Or.inl hx
      · exact Or.inr hz

variable {a : F × ℝ → A} {b : G × ℝ → B} {φ : F ≃ₘ^∞⟮J, J'⟯ G} {i : A → M} {j : B → M}
  {i' : A → M'} {j' : B → M'}

/-- **Existence.**  Two pieces are glued along their end collars by any diffeomorphism of the
boundary pieces; the underlying space is the quotient of their disjoint union. -/
theorem exists_isGluing (ha : IsEndCollar J I a) (hb : IsEndCollar J' I b) :
    ∃ (_ : ChartedSpace H (GluedSpace a fun p : F × ℝ => b (φ p.1, -p.2)))
      (_ : IsManifold I ∞ (GluedSpace a fun p : F × ℝ => b (φ p.1, -p.2))),
      IsGluing I a b φ (GluedSpace.inl a fun p : F × ℝ => b (φ p.1, -p.2))
        (GluedSpace.inr a fun p : F × ℝ => b (φ p.1, -p.2)) :=
  Collar.exists_isGluing ha hb φ

/-- **Uniqueness.**  Two manifolds glued from the same pieces in the same way are diffeomorphic by
exactly one diffeomorphism that commutes with the inclusions of the pieces. -/
theorem existsUnique_diffeomorph (h : IsGluing I a b φ i j) (h' : IsGluing I a b φ i' j') :
    ∃! Φ : M ≃ₘ^∞⟮I, I⟯ M', (∀ x, Φ (i x) = i' x) ∧ ∀ y, Φ (j y) = j' y :=
  h.existsUnique_diffeomorph h'

/-- A manifold glued from two Hausdorff manifolds is Hausdorff, because the collars are closed
upwards. -/
theorem t2Space [T2Space A] [T2Space B] (h : IsGluing I a b φ i j) : T2Space M :=
  h.t2Space

/-- A glued manifold is compact exactly when its pieces are compact up to their collars. -/
theorem compactSpace_iff [T2Space M] (h : IsGluing I a b φ i j) :
    CompactSpace M ↔ IsCompact (a '' {p | 0 < p.2})ᶜ ∧ IsCompact (b '' {p | 0 < p.2})ᶜ :=
  h.compactSpace_iff

/-- **The orientation.**  When the collars preserve orientation, a glued manifold has an orientation
which agrees with those of the pieces if the gluing diffeomorphism reverses the orientation of the
boundary, and exactly one. -/
theorem existsUnique_orientation [FiniteDimensional ℝ E] [FiniteDimensional ℝ E₁]
    [FiniteDimensional ℝ E₂] {oF : Manifold.Orientation J F} {oG : Manifold.Orientation J' G}
    {oA : Manifold.Orientation I A} {oB : Manifold.Orientation I B} (h : IsGluing I a b φ i j)
    (hoa : (Skein.thickenedOrientation oF).Preserves oA a)
    (hob : (Skein.thickenedOrientation oG).Preserves oB b) (hφ : oF.Reverses oG φ) :
    ∃! oM : Manifold.Orientation I M, IsOrientedGluing oA oB oM a b φ i j :=
  h.existsUnique_orientation hoa hob hφ

end General

/-! ### Space -/

/-- The end of space, lacking the sphere at infinity, has the polar coordinates `(p, t) ↦ eᵗ p` as
a collar. -/
theorem isEndCollar_polar : IsEndCollar (𝓡 2) (𝓡 3) WRT.Hemisphere.polar where
  isLocalDiffeomorph := WRT.Hemisphere.isLocalDiffeomorph_polar
  injective := WRT.Hemisphere.injective_polar
  isClosed_image := by
    have h : WRT.Hemisphere.polar '' {p | 0 ≤ p.2} = {x | 1 ≤ ‖x‖} := by
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        rw [mem_ofPred_eq, WRT.Hemisphere.norm_polar]
        exact Real.one_le_exp hp
      · intro hx
        have h0 : (0 : ℝ) < ‖x‖ := lt_of_lt_of_le one_pos hx
        refine ⟨(⟨‖x‖⁻¹ • x, ?_⟩, Real.log ‖x‖), Real.log_nonneg hx, ?_⟩
        · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']
        · rw [WRT.Hemisphere.polar, Real.exp_log h0, smul_inv_smul₀ h0.ne']
    rw [h]
    exact isClosed_le continuous_const continuous_norm

/-- The same coordinates run backwards are no collar of an end: they lead to the origin, which is a
point of space. -/
theorem not_isEndCollar_polar_neg :
    ¬ IsEndCollar (𝓡 2) (𝓡 3) fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ =>
      WRT.Hemisphere.polar (p.1, -p.2) := by
  intro h
  let u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hlim : Tendsto (fun t : ℝ => WRT.Hemisphere.polar (u, -t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => Real.exp (-t) • (u : EuclideanSpace ℝ (Fin 3))) atTop
        (𝓝 ((0 : ℝ) • (u : EuclideanSpace ℝ (Fin 3)))) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero).smul_const _
    rwa [zero_smul] at h1
  obtain ⟨p, -, hp⟩ := h.isClosed_image.mem_of_tendsto hlim
    ((eventually_ge_atTop 0).mono fun t ht => ⟨(u, t), ht, rfl⟩)
  exact WRT.Hemisphere.polar_ne_zero _ hp

/-! ### The 3-sphere -/

/-- The 3-sphere has the dimension `3` as the unit sphere of `ℝ⁴`. -/
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- **The sphere.**  The 3-sphere is glued from two balls along their boundary spheres: the two
balls, without their boundaries, are copies of space, placed in the sphere by the inverse
stereographic projections from two opposite points. -/
theorem isGluing_sphere (v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    IsGluing (𝓡 3) WRT.Hemisphere.polar WRT.Hemisphere.polar
      (Diffeomorph.refl (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞)
      (Manifold.sphereBall v) (Manifold.sphereBall' v) where
  isEndCollar_left := isEndCollar_polar
  isEndCollar_right := isEndCollar_polar
  isLocalDiffeomorph_left := Manifold.isLocalDiffeomorph_sphereBall v
  isLocalDiffeomorph_right := Manifold.isLocalDiffeomorph_sphereBall' v
  injective_left := Manifold.injective_sphereBall v
  injective_right := Manifold.injective_sphereBall' v
  range_union_range := by
    rw [Manifold.range_sphereBall, Manifold.range_sphereBall', ← compl_inter, compl_univ_iff,
      ← disjoint_iff_inter_eq_empty, disjoint_singleton]
    exact ne_neg_of_mem_unit_sphere ℝ v
  apply_eq_apply_iff x y := by
    have key : ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ∀ t : ℝ,
        EuclideanGeometry.inversion 0 1 (WRT.Hemisphere.polar (p, t)) =
          WRT.Hemisphere.polar (p, -t) := fun p t => by
      rw [Manifold.inversion_zero_one, WRT.Hemisphere.norm_polar, WRT.Hemisphere.polar,
        WRT.Hemisphere.polar, smul_smul, Real.exp_neg]
      congr 1
      field_simp
    constructor
    · intro h
      have hx : x ≠ 0 := by
        rintro rfl
        have h1 : Manifold.sphereBall' v y ∈ range (Manifold.sphereBall' (n := 3) v) := ⟨y, rfl⟩
        rw [← h, Manifold.sphereBall_zero, Manifold.range_sphereBall'] at h1
        exact h1 rfl
      obtain ⟨⟨p, t⟩, rfl⟩ : x ∈ range WRT.Hemisphere.polar := by
        have h0 : (0 : ℝ) < ‖x‖ := norm_pos_iff.2 hx
        refine ⟨(⟨‖x‖⁻¹ • x, ?_⟩, Real.log ‖x‖), ?_⟩
        · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']
        · rw [WRT.Hemisphere.polar, Real.exp_log h0, smul_inv_smul₀ h0.ne']
      rw [Manifold.sphereBall_eq_sphereBall'_inversion v hx, key] at h
      exact ⟨p, t, rfl, Manifold.injective_sphereBall' v h⟩
    · rintro ⟨p, t, rfl, rfl⟩
      rw [Manifold.sphereBall_eq_sphereBall'_inversion v (WRT.Hemisphere.polar_ne_zero _), key]
      rfl

/-- **The oriented sphere.**  The oriented 3-sphere is glued from an oriented ball and a second copy
of it with the opposite orientation. -/
theorem exists_isOrientedGluing_sphere (v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ∃ oE : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      IsOrientedGluing oE (-oE) o WRT.Hemisphere.polar WRT.Hemisphere.polar
        (Diffeomorph.refl (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞)
        (Manifold.sphereBall v) (Manifold.sphereBall' v) := by
  obtain ⟨w, hw⟩ := Manifold.Orientation.exists_ofModel_preserves (n := ∞) (by simp)
    (Manifold.isLocalDiffeomorph_sphereBall v) o
  refine ⟨Manifold.Orientation.ofModel _ w, isGluing_sphere v, hw, ?_⟩
  exact Manifold.Orientation.neg_preserves_iff.2
    (Manifold.Orientation.reverses_of_eq_comp_inversion (n := ∞) (by simp)
      (Manifold.isLocalDiffeomorph_sphereBall v) (Manifold.isLocalDiffeomorph_sphereBall' v)
      (fun x hx => Manifold.sphereBall_eq_sphereBall'_inversion v hx) hw)

/-- Two balls with the same orientation are not glued by the identity to an oriented sphere. -/
theorem not_isOrientedGluing_sphere (v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (w : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 3))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))))) :
    ¬ IsOrientedGluing (Manifold.Orientation.ofModel (𝓡 3) w)
      (Manifold.Orientation.ofModel (𝓡 3) w) o WRT.Hemisphere.polar WRT.Hemisphere.polar
        (Diffeomorph.refl (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞)
        (Manifold.sphereBall v) (Manifold.sphereBall' v) := fun h =>
  (h.preserves_right 0).not_neg (Manifold.Orientation.reverses_of_eq_comp_inversion (n := ∞)
    (by simp) (Manifold.isLocalDiffeomorph_sphereBall v) (Manifold.isLocalDiffeomorph_sphereBall' v)
    (fun x hx => Manifold.sphereBall_eq_sphereBall'_inversion v hx) h.preserves_left 0)

/-! ### The cylinder -/

/-- The identity of the cylinder over the circle is a collar of its upper end. -/
theorem isEndCollar_id :
    IsEndCollar (𝓡 1) ((𝓡 1).prod 𝓘(ℝ, ℝ)) (id : Circle × ℝ → Circle × ℝ) where
  isLocalDiffeomorph := (Diffeomorph.refl _ _ _).isLocalDiffeomorph
  injective := injective_id
  isClosed_image := by
    rw [image_id]
    exact isClosed_le continuous_const continuous_snd

/-- The map `(z, t) ↦ (z, t³)` is a homeomorphism of the cylinder, but it is no collar of the upper
end, because its inverse is not smooth. -/
theorem not_isEndCollar_cube :
    ¬ IsEndCollar (𝓡 1) ((𝓡 1).prod 𝓘(ℝ, ℝ)) fun q : Circle × ℝ => (q.1, q.2 ^ 3) := by
  intro h
  have h0 := h.isLocalDiffeomorph (1, 0)
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      (fun s : ℝ => (h0.localInverse ((1 : Circle), s)).2) ((0 : ℝ) ^ 3) :=
    contMDiffAt_snd.comp _ (h0.localInverse_contMDiffAt.comp _
      (contMDiffAt_const.prodMk contMDiffAt_id))
  have h2 : DifferentiableAt ℝ (fun s : ℝ => (h0.localInverse ((1 : Circle), s)).2) ((0 : ℝ) ^ 3) :=
    h1.contDiffAt.differentiableAt (by simp)
  have h3 : ∀ᶠ s : ℝ in 𝓝 ((0 : ℝ) ^ 3), (h0.localInverse ((1 : Circle), s)).2 ^ 3 = s := by
    have h4 : Tendsto (fun s : ℝ => ((1 : Circle), s)) (𝓝 ((0 : ℝ) ^ 3))
        (𝓝 ((1 : Circle), (0 : ℝ) ^ 3)) := tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [h4.eventually h0.localInverse_eventuallyEq_right] with s hs
    exact congrArg Prod.snd hs
  have h5 := (h2.hasDerivAt.pow 3).congr_of_eventuallyEq (h3.mono fun s hs => hs.symm)
  have h6 := h5.unique (hasDerivAt_id _)
  have h7 : (h0.localInverse ((1 : Circle), (0 : ℝ) ^ 3)).2 = 0 := by
    have := h3.self_of_nhds
    simpa using this
  rw [h7] at h6
  norm_num at h6

/-- A cylinder glued into the middle of a cylinder: the collar `(z, t) ↦ (z, -exp (-t))` ends at the
points of height `0`, so that this is no gluing along ends. -/
theorem not_isGluing_cylinder :
    ¬ IsGluing ((𝓡 1).prod 𝓘(ℝ, ℝ)) (fun q : Circle × ℝ => (q.1, -Real.exp (-q.2)))
      (id : Circle × ℝ → Circle × ℝ) (Diffeomorph.refl (𝓡 1) Circle ∞)
      (id : Circle × ℝ → Circle × ℝ) (fun q : Circle × ℝ => (q.1, -Real.exp q.2)) := by
  intro h
  have hlim : Tendsto (fun t : ℝ => ((1 : Circle), -Real.exp (-t))) atTop (𝓝 (1, 0)) := by
    refine tendsto_const_nhds.prodMk_nhds ?_
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.neg
  obtain ⟨⟨z, t⟩, -, hzt⟩ := h.isEndCollar_left.isClosed_image.mem_of_tendsto hlim
    ((eventually_ge_atTop 0).mono fun t ht => ⟨(1, t), ht, rfl⟩)
  have h1 : -Real.exp (-t) = 0 := congrArg Prod.snd hzt
  exact (Real.exp_pos (-t)).ne' (neg_eq_zero.1 h1)

end Published2.Collar.EndCollarSanity
