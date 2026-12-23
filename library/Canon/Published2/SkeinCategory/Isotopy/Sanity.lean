/-
Tests for the isotopies of coloured ribbon graphs in a thickened surface.
-/
import Canon.Lemmas.FurtherNotions.SurfaceDeformation.Invariance
import Canon.Lemmas.RibbonGraph.Diagrams
import Canon.Lemmas.RibbonGraph.TurnedAnnulus
import Canon.Published2.RibbonIsotopy
import Canon.Published2.SkeinCategory.Isotopy

/-!
# Tests for the isotopies of coloured ribbon graphs in a thickened surface

A diagram that does not move and a coupon that moves along a segment are isotopies. They can be run
backwards and one after the other. The points swept out by an isotopy form a compact set. Isotopic
diagrams have the same ribbon graph and give the same morphism of the skein category. An annulus
whose framing makes a full turn is not isotopic to the annulus without the turn.
-/

namespace Published2.SkeinCategory.IsotopySanity

open CategoryTheory MonoidalCategory FurtherNotions.RibbonGraphB.SurfaceDiagram RibbonGraphB Set
  TopologicalSpace
open scoped ContDiff Manifold

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {M : Type*}
  [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]
  {U : Opens M} {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- Example. A diagram that does not move is an isotopy. -/
theorem isIsotopy_const (F : SurfaceDiagram U X Y) : IsIsotopy fun _ => F := by
  have h : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (Prod.snd : ℝ × ℝ → ℝ) := contDiff_snd.contMDiff
  have h' : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (Prod.snd : ℝ × ℝ × ℝ → ℝ × ℝ) :=
    contDiff_snd.contMDiff
  exact ⟨F.graph, F.colouring, fun r z => F.strand r z.2, fun r z => F.framing r z.2,
    fun c z => F.plaque c z.2,
    fun r => ⟨((F.strand_contMDiff r).1.comp h).contMDiffOn,
      ((F.strand_contMDiff r).2.comp contDiff_snd).contDiffOn⟩,
    fun r => ⟨((F.framing_contMDiff r).1.comp h).contMDiffOn,
      ((F.framing_contMDiff r).2.comp contDiff_snd).contDiffOn⟩,
    fun c => ⟨((F.plaque_contMDiff c).1.comp h').contMDiffOn,
      ((F.plaque_contMDiff c).2.comp contDiff_snd).contDiffOn⟩, fun _ _ => rfl⟩

/-- Example. Over the square a coupon without ribbons can be moved along a segment. -/
theorem isotopic_floatingAt {A B : Boundary C} (hA : A.pts = ∅) (hB : B.pts = ∅) {o o' : ℝ × ℝ × ℝ}
    (ho : o ∈ openCube) (h : (o.1, o.2.1 + 1 / 2, o.2.2 + 1 / 3) ∈ openCube) (ho' : o' ∈ openCube)
    (h' : (o'.1, o'.2.1 + 1 / 2, o'.2.2 + 1 / 3) ∈ openCube) (f : 𝟙_ C ⟶ 𝟙_ C) :
    Isotopic (Diagram.floatingAt hA hB o ho h f).toSurface
      (Diagram.floatingAt hA hB o' ho' h' f).toSurface := by
  have hcube : Convex ℝ openCube := by
    have e : openCube = Ioo 0 1 ×ˢ Ioo 0 1 ×ˢ Ioo 0 1 := by
      ext p
      simp [openCube, openSquare, and_assoc]
    rw [e]
    exact (convex_Ioo 0 1).prod ((convex_Ioo 0 1).prod (convex_Ioo 0 1))
  let p (t : ℝ) : ℝ × ℝ × ℝ := o + t • (o' - o)
  let T (t : ℝ) : ℝ := projIcc 0 1 zero_le_one t
  have hp (t : ℝ) : p (T t) ∈ openCube := hcube.add_smul_sub_mem ho ho' (projIcc _ _ _ t).2
  have hp' (t : ℝ) : ((p (T t)).1, (p (T t)).2.1 + 1 / 2, (p (T t)).2.2 + 1 / 3) ∈ openCube := by
    convert hcube.add_smul_sub_mem h h' (projIcc (0 : ℝ) 1 zero_le_one t).2 using 1
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · change o.2.1 + T t * (o'.2.1 - o.2.1) + 1 / 2 =
        o.2.1 + 1 / 2 + T t * (o'.2.1 + 1 / 2 - (o.2.1 + 1 / 2))
      ring
    · change o.2.2 + T t * (o'.2.2 - o.2.2) + 1 / 3 =
        o.2.2 + 1 / 3 + T t * (o'.2.2 + 1 / 3 - (o.2.2 + 1 / 3))
      ring
  have hd : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => flatPlaque (p z.1) (1 / 2) (1 / 3) z.2 := by
    unfold flatPlaque
    fun_prop
  have hcongr : ∀ q q' (hq : q ∈ openCube), q = q' → ∀ hq₁ hq' hq₁',
      (Diagram.floatingAt hA hB q hq hq₁ f).toSurface =
        (Diagram.floatingAt hA hB q' hq' hq₁' f).toSurface := by
    rintro q _ hq rfl _ _ _
    rfl
  refine ⟨fun t => (Diagram.floatingAt hA hB (p (T t)) (hp t) (hp' t) f).toSurface, ?_, ?_, ?_⟩
  · refine ⟨couponGraph, ⟨fun r => r.elim0, fun _ => f⟩, fun r => r.elim0, fun r => r.elim0,
      fun _ z => surfacePt (flatPlaque (p z.1) (1 / 2) (1 / 3) z.2),
      fun r => r.elim0, fun r => r.elim0, fun _ => ⟨?_, ?_⟩, fun t ht => ?_⟩
    · exact (hd.fst.prodMk hd.snd.fst).contMDiff.contMDiffOn
    · exact hd.snd.snd.contDiffOn
    · have e : T t = t := congrArg Subtype.val (projIcc_of_mem _ ht)
      refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Prod.ext (funext fun r => r.elim0)
        (Prod.ext (funext fun r => r.elim0) (funext fun _ => ?_)))))
      change (fun q => surfacePt (flatPlaque (p (T t)) (1 / 2) (1 / 3) q)) = _
      rw [e]
      rfl
  · refine hcongr _ _ _ ?_ _ _ _
    simp [p, T]
  · refine hcongr _ _ _ ?_ _ _ _
    simp [p, T]

/-- Property. Isotopic diagrams are diagrams of one ribbon graph. -/
theorem graph_eq {F F' : SurfaceDiagram U X Y} (h : Isotopic F F') : F.graph = F'.graph := by
  obtain ⟨E, ⟨Γ, x, γ, ν, κ, -, -, -, hE⟩, rfl, rfl⟩ := h
  exact (congrArg Sigma.fst (hE 0 ⟨le_rfl, zero_le_one⟩)).trans
    (congrArg Sigma.fst (hE 1 ⟨zero_le_one, le_rfl⟩)).symm

/-- Property. Isotopic diagrams have coupons of the same colours. -/
theorem colours_eq {F F' : SurfaceDiagram U X Y} (h : Isotopic F F') :
    range (fun c => Arrow.mk (F.colouring.coupon c)) =
      range fun c => Arrow.mk (F'.colouring.coupon c) := by
  obtain ⟨E, ⟨Γ, x, γ, ν, κ, -, -, -, hE⟩, rfl, rfl⟩ := h
  have hc (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      range (fun c => Arrow.mk ((E t).colouring.coupon c)) =
        range fun c => Arrow.mk (x.coupon c) :=
    congrArg (fun d : Data C M => range fun c => Arrow.mk (d.2.1.coupon c)) (hE t ht)
  exact (hc 0 ⟨le_rfl, zero_le_one⟩).trans (hc 1 ⟨zero_le_one, le_rfl⟩).symm

/-- Property. An isotopy can be run backwards. -/
theorem isotopic_symm {F F' : SurfaceDiagram U X Y} (h : Isotopic F F') : Isotopic F' F := by
  obtain ⟨E, ⟨Γ, x, γ, ν, κ, hγ, hν, hκ, hE⟩, rfl, rfl⟩ := h
  have hI {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 1 - t ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
  have h2 : ContDiff ℝ ∞ fun z : ℝ × ℝ => (1 - z.1, z.2) := by fun_prop
  have h3 : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => (1 - z.1, z.2) := by fun_prop
  have m2 : MapsTo (fun z : ℝ × ℝ => (1 - z.1, z.2)) (Icc 0 1 ×ˢ univ) (Icc 0 1 ×ˢ univ) :=
    fun z hz => ⟨hI hz.1, trivial⟩
  have m3 : MapsTo (fun z : ℝ × ℝ × ℝ => (1 - z.1, z.2)) (Icc 0 1 ×ˢ univ) (Icc 0 1 ×ˢ univ) :=
    fun z hz => ⟨hI hz.1, trivial⟩
  refine ⟨fun t => E (1 - t), ⟨Γ, x, fun r z => γ r (1 - z.1, z.2), fun r z => ν r (1 - z.1, z.2),
    fun c z => κ c (1 - z.1, z.2),
    fun r => ⟨(hγ r).1.comp h2.contMDiff.contMDiffOn m2, (hγ r).2.comp h2.contDiffOn m2⟩,
    fun r => ⟨(hν r).1.comp h2.contMDiff.contMDiffOn m2, (hν r).2.comp h2.contDiffOn m2⟩,
    fun c => ⟨(hκ c).1.comp h3.contMDiff.contMDiffOn m3, (hκ c).2.comp h3.contDiffOn m3⟩,
    fun t ht => hE _ (hI ht)⟩, ?_, ?_⟩
  · beta_reduce
    rw [sub_zero]
  · beta_reduce
    rw [sub_self]

/-- Two smooth families, of which the first ends where the second begins, run one after the other,
each of them slowed down where they meet. -/
private theorem contMDiff_glue {A E H N : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace N] [ChartedSpace H N] {f f' : ℝ × A → N}
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × A) I ∞ f (Icc 0 1 ×ˢ univ))
    (hf' : ContMDiffOn 𝓘(ℝ, ℝ × A) I ∞ f' (Icc 0 1 ×ˢ univ)) (h : ∀ a, f (1, a) = f' (0, a)) :
    ContMDiff 𝓘(ℝ, ℝ × A) I ∞ fun z : ℝ × A =>
      if z.1 ≤ 1 / 2 then f (Real.smoothTransition (3 * z.1), z.2)
        else f' (Real.smoothTransition (3 * z.1 - 2), z.2) := by
  have hs {g : ℝ × A → N} (hg : ContMDiffOn 𝓘(ℝ, ℝ × A) I ∞ g (Icc 0 1 ×ˢ univ)) (c : ℝ) :
      ContMDiff 𝓘(ℝ, ℝ × A) I ∞ fun z : ℝ × A => g (Real.smoothTransition (3 * z.1 - c), z.2) := by
    have h : ContDiff ℝ ∞ fun z : ℝ × A => (Real.smoothTransition (3 * z.1 - c), z.2) :=
      (Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_fst).sub contDiff_const)).prodMk contDiff_snd
    exact hg.comp_contMDiff h.contMDiff fun z =>
      ⟨⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, trivial⟩
  intro z
  rcases lt_or_ge z.1 (2 / 3) with hz | hz
  · refine (hs hf 0 z).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_Iio.preimage continuous_fst).mem_nhds hz] with w hw
    rw [sub_zero]
    split_ifs with hw'
    · rfl
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith [show w.1 < 2 / 3 from hw]),
        Real.smoothTransition.one_of_one_le (by linarith), h]
  · refine (hs hf' 2 z).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds
      (show (1 / 2 : ℝ) < z.1 by linarith)] with w hw
    exact if_neg (not_le.2 hw)

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] in
/-- To choose between two points with tangent vectors is to choose the points and the vectors. -/
private theorem tangent_ite (c : Prop) (x y : M × ℝ) (v w : ℝ × ℝ × ℝ) : ∀ [Decidable c],
    (⟨(if c then x else y).1, ((if c then v else w).1, (if c then v else w).2.1)⟩ :
      TangentBundle 𝓘(ℝ, ℝ × ℝ) M) = if c then ⟨x.1, (v.1, v.2.1)⟩ else ⟨y.1, (w.1, w.2.1)⟩
  | .isTrue _ => rfl
  | .isFalse _ => rfl

/-- Property. Isotopies can be run one after the other. -/
theorem isotopic_trans {F F' F'' : SurfaceDiagram U X Y} (h : Isotopic F F')
    (h' : Isotopic F' F'') : Isotopic F F'' := by
  obtain ⟨E, ⟨Γ, x, γ, ν, κ, hγ, hν, hκ, hE⟩, rfl, rfl⟩ := h
  obtain ⟨E', ⟨Γ', x', γ', ν', κ', hγ', hν', hκ', hE'⟩, h0, rfl⟩ := h'
  have e : dataAt x γ ν κ 1 = dataAt x' γ' ν' κ' 0 := (hE 1 ⟨zero_le_one, le_rfl⟩).symm.trans
    ((congrArg data h0).symm.trans (hE' 0 ⟨le_rfl, zero_le_one⟩))
  obtain rfl : Γ = Γ' := congrArg Sigma.fst e
  have e := eq_of_heq (Sigma.mk.inj e).2
  obtain rfl : x = x' := congrArg Prod.fst e
  have eγ r s : γ r (1, s) = γ' r (0, s) := congrArg (fun d => d.2.1 r s) e
  have eν r s : ν r (1, s) = ν' r (0, s) := congrArg (fun d => d.2.2.1 r s) e
  have eκ c q : κ c (1, q) = κ' c (0, q) := congrArg (fun d => d.2.2.2 c q) e
  let a (t : ℝ) := Real.smoothTransition (3 * t)
  let b (t : ℝ) := Real.smoothTransition (3 * t - 2)
  refine ⟨fun t => if t ≤ 1 / 2 then E (a t) else E' (b t), ⟨Γ, x,
    fun r z => if z.1 ≤ 1 / 2 then γ r (a z.1, z.2) else γ' r (b z.1, z.2),
    fun r z => if z.1 ≤ 1 / 2 then ν r (a z.1, z.2) else ν' r (b z.1, z.2),
    fun c z => if z.1 ≤ 1 / 2 then κ c (a z.1, z.2) else κ' c (b z.1, z.2),
    fun r => ⟨?_, ?_⟩, fun r => ⟨?_, ?_⟩, fun c => ⟨?_, ?_⟩, fun t ht => ?_⟩, ?_, ?_⟩
  · exact ((contMDiff_glue (hγ r).1 (hγ' r).1 fun s => congrArg Prod.fst (eγ r s)).congr
      fun z => apply_ite Prod.fst _ _ _).contMDiffOn
  · exact ((contMDiff_glue (hγ r).2.contMDiffOn (hγ' r).2.contMDiffOn
      fun s => congrArg Prod.snd (eγ r s)).congr
        fun z => apply_ite Prod.snd _ _ _).contDiff.contDiffOn
  · refine ((contMDiff_glue (hν r).1 (hν' r).1 fun s => ?_).congr fun z => ?_).contMDiffOn
    · rw [eγ, eν]
    · exact tangent_ite _ _ _ _ _
  · exact ((contMDiff_glue (hν r).2.contMDiffOn (hν' r).2.contMDiffOn
      fun s => congrArg (fun v => v.2.2) (eν r s)).congr
        fun z => apply_ite (fun v : ℝ × ℝ × ℝ => v.2.2) _ _ _).contDiff.contDiffOn
  · exact ((contMDiff_glue (hκ c).1 (hκ' c).1 fun q => congrArg Prod.fst (eκ c q)).congr
      fun z => apply_ite Prod.fst _ _ _).contMDiffOn
  · exact ((contMDiff_glue (hκ c).2.contMDiffOn (hκ' c).2.contMDiffOn
      fun q => congrArg Prod.snd (eκ c q)).congr
        fun z => apply_ite Prod.snd _ _ _).contDiff.contDiffOn
  · have m {s : ℝ} : Real.smoothTransition s ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    by_cases h : t ≤ 1 / 2
    · simpa only [dataAt, if_pos h] using hE _ m
    · simpa only [dataAt, if_neg h] using hE' _ m
  · simp [a]
  · norm_num [b]

/-- Property. Isotopic diagrams give the same morphism of the skein category. -/
theorem homMk_eq [BraidedCategory C] [Preadditive C] {k : Type w} [CommRing k] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [T2Space M] {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : TensorCat.IsRibbon θ) {F F' : SurfaceDiagram U X Y} (h : Isotopic F F') :
    SkeinCat.homMk k θ F = SkeinCat.homMk k θ F' := by
  obtain ⟨E, ⟨Γ, x, γ, ν, κ, hγ, hν, hκ, hE⟩, rfl, rfl⟩ := h
  have h0 := hE 0 ⟨le_rfl, zero_le_one⟩
  obtain rfl : (E 0).graph = Γ := congrArg Sigma.fst h0
  obtain rfl : (E 0).colouring = x := congrArg Prod.fst (eq_of_heq (Sigma.mk.inj h0).2)
  exact FurtherNotions.SurfaceDeformation.homMk_eq_of_isDeformationStep k hθ
    ⟨γ, ν, κ, ⟨hγ, hν, hκ⟩, fun t ht => ⟨E t, hE t ht⟩, h0, hE 1 ⟨zero_le_one, le_rfl⟩⟩

/-- Property. The points of an isotopy, with their times, form a compact set. -/
theorem isCompact_points {E : ℝ → SurfaceDiagram U X Y} (h : IsIsotopy E) :
    IsCompact {z : ℝ × M × ℝ | z.1 ∈ Icc (0 : ℝ) 1 ∧ z.2 ∈ (E z.1).support} := by
  obtain ⟨Γ, x, γ, ν, κ, hγ, hν, hκ, hE⟩ := h
  have cγ (r : Fin Γ.ribbons) : ContinuousOn (γ r) (Icc (0 : ℝ) 1 ×ˢ univ) :=
    (hγ r).1.continuousOn.prodMk (hγ r).2.continuousOn
  have cκ (c : Fin Γ.coupons) : ContinuousOn (κ c) (Icc (0 : ℝ) 1 ×ˢ univ) :=
    (hκ c).1.continuousOn.prodMk (hκ c).2.continuousOn
  have h1 : IsCompact (⋃ r, (fun z : ℝ × ℝ => (z.1, γ r z)) '' (Icc (0 : ℝ) 1 ×ˢ Icc 0 1)) :=
    isCompact_iUnion fun r => (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      (continuousOn_fst.prodMk ((cγ r).mono (prod_mono le_rfl (subset_univ _))))
  have h2 : IsCompact (⋃ c, (fun z : ℝ × ℝ × ℝ => (z.1, κ c z)) '' (Icc (0 : ℝ) 1 ×ˢ unitSquare)) :=
    isCompact_iUnion fun c => (isCompact_Icc.prod
      (isCompact_Icc.prod isCompact_Icc : IsCompact unitSquare)).image_of_continuousOn
        (continuousOn_fst.prodMk ((cκ c).mono (prod_mono le_rfl (subset_univ _))))
  have h3 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (E t).support =
      (⋃ r, (fun s => γ r (t, s)) '' Icc 0 1) ∪ ⋃ c, (fun q => κ c (t, q)) '' unitSquare :=
    congrArg (fun d : Data C M => (⋃ r, d.2.2.1 r '' Icc 0 1) ∪ ⋃ c, d.2.2.2.2 c '' unitSquare)
      (hE t ht)
  convert h1.union h2 using 1
  ext ⟨t, q⟩
  constructor
  · rintro ⟨ht, hq⟩
    change q ∈ (E t).support at hq
    rw [h3 t ht] at hq
    rcases hq with hq | hq
    · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hq
      exact Or.inl (mem_iUnion.2 ⟨r, (t, s), ⟨ht, hs⟩, rfl⟩)
    · obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 hq
      exact Or.inr (mem_iUnion.2 ⟨c, (t, p), ⟨ht, hp⟩, rfl⟩)
  · rintro (hq | hq)
    · obtain ⟨r, ⟨t', s⟩, ⟨ht, hs⟩, e⟩ := mem_iUnion.1 hq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      refine ⟨ht, (h3 t' ht).superset (Or.inl (mem_iUnion.2 ⟨r, s, hs, rfl⟩))⟩
    · obtain ⟨c, ⟨t', p⟩, ⟨ht, hp⟩, e⟩ := mem_iUnion.1 hq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ⟨ht, (h3 t' ht).superset (Or.inr (mem_iUnion.2 ⟨c, p, hp, rfl⟩))⟩

/-- A family of tangent vectors of the plane is smooth exactly when the points and the vectors
are. -/
private theorem contMDiffOn_tangent_plane_iff {p v : ℝ × ℝ → ℝ × ℝ} {s : Set (ℝ × ℝ)} :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞
        (fun z => (⟨p z, v z⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) s ↔
      ContDiffOn ℝ ∞ p s ∧ ContDiffOn ℝ ∞ v s := by
  rw [← contMDiffOn_iff_contDiffOn, ← contMDiffOn_iff_contDiffOn]
  simp only [ContMDiffOn, Bundle.contMDiffWithinAt_totalSpace, trivializationAt_model_space_apply]
  exact forall₂_and

/-- The data of a diagram over the square, seen over the open square of the plane. -/
private def toPlane (d : Σ Γ : RibbonGraphB, Γ.Colouring C × (Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ) ×
    (Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ) × (Fin Γ.coupons → ℝ × ℝ → ℝ × ℝ × ℝ)) : Data C (ℝ × ℝ) :=
  ⟨d.1, d.2.1, fun r s => surfacePt (d.2.2.1 r s), d.2.2.2.1, fun c q => surfacePt (d.2.2.2.2 c q)⟩

/-- The data of a diagram over the open square of the plane, seen over the square. -/
private def ofPlane (d : Data C (ℝ × ℝ)) : Σ Γ : RibbonGraphB, Γ.Colouring C ×
    (Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ) × (Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ) ×
      (Fin Γ.coupons → ℝ × ℝ → ℝ × ℝ × ℝ) :=
  ⟨d.1, d.2.1, fun r s => ((d.2.2.1 r s).1.1, (d.2.2.1 r s).1.2, (d.2.2.1 r s).2), d.2.2.2.1,
    fun c q => ((d.2.2.2.2 c q).1.1, (d.2.2.2.2 c q).1.2, (d.2.2.2.2 c q).2)⟩

/-- Property. Over the square these are the smooth isotopies of ribbon graphs in the cube. -/
theorem isotopic_toSurface_iff {A B : Boundary C} (D D' : Diagram A B) :
    Isotopic D.toSurface D'.toSurface ↔ RibbonIsotopy.IsSmoothIsotopy D D' := by
  constructor
  · rintro ⟨E, ⟨Γ, x, γ, ν, κ, hγ, hν, hκ, hE⟩, h0, h1⟩
    have hD := hE 0 ⟨le_rfl, zero_le_one⟩
    have hD' := hE 1 ⟨zero_le_one, le_rfl⟩
    rw [h0] at hD
    rw [h1] at hD'
    obtain rfl : D.graph = Γ := congrArg Sigma.fst hD
    obtain rfl : D.colouring = x := congrArg Prod.fst (eq_of_heq (Sigma.mk.inj hD).2)
    refine ⟨fun r z => ((γ r z).1.1, (γ r z).1.2, (γ r z).2), ν,
      fun c z => ((κ c z).1.1, (κ c z).1.2, (κ c z).2), fun r => ?_, fun r => ?_, fun c => ?_,
      fun t ht => ⟨(E t).ofSurface, congrArg ofPlane (hE t ht)⟩, congrArg ofPlane hD,
      congrArg ofPlane hD'⟩
    · have h := contMDiffOn_iff_contDiffOn.1 (hγ r).1
      exact h.fst.prodMk (h.snd.prodMk (hγ r).2)
    · have h := (contMDiffOn_tangent_plane_iff.1 (hν r).1).2
      exact h.fst.prodMk (h.snd.prodMk (hν r).2)
    · have h := contMDiffOn_iff_contDiffOn.1 (hκ c).1
      exact h.fst.prodMk (h.snd.prodMk (hκ c).2)
  · rintro ⟨γ, ν, κ, hγ, hν, hκ, hS, h0, h1⟩
    classical
    choose S hS using hS
    let E (t : ℝ) : SurfaceDiagram openSquareOpens A.toSurface B.toSurface :=
      if ht : t ∈ Icc (0 : ℝ) 1 then (S t ht).toSurface else D.toSurface
    have hE (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : data (E t) = dataAt D.colouring
        (fun r z => surfacePt (γ r z)) ν (fun c z => surfacePt (κ c z)) t := by
      rw [show E t = (S t ht).toSurface from dif_pos ht]
      exact congrArg toPlane (hS t ht)
    refine ⟨E, ⟨D.graph, D.colouring, fun r z => surfacePt (γ r z), ν,
      fun c z => surfacePt (κ c z), fun r => ⟨?_, (hγ r).snd.snd⟩, fun r => ⟨?_, (hν r).snd.snd⟩,
      fun c => ⟨?_, (hκ c).snd.snd⟩, hE⟩, ?_, ?_⟩
    · exact contMDiffOn_iff_contDiffOn.2 ((hγ r).fst.prodMk (hγ r).snd.fst)
    · exact contMDiffOn_tangent_plane_iff.2
        ⟨(hγ r).fst.prodMk (hγ r).snd.fst, (hν r).fst.prodMk (hν r).snd.fst⟩
    · exact contMDiffOn_iff_contDiffOn.2 ((hκ c).fst.prodMk (hκ c).snd.fst)
    · exact data_injective ((hE 0 ⟨le_rfl, zero_le_one⟩).trans (congrArg toPlane h0).symm)
    · exact data_injective ((hE 1 ⟨zero_le_one, le_rfl⟩).trans (congrArg toPlane h1).symm)

/-- Non-example. Over the square an annulus whose framing makes a full turn is not isotopic to the
annulus without the turn. -/
theorem not_isotopic_turnedAnnulus (V : C) :
    ¬ Isotopic (Diagram.roundAnnulus V true).toSurface (Diagram.turnedAnnulus V).toSurface :=
  fun h => Diagram.not_isDeformableTo_turnedAnnulus V
    (.rel _ _ (.inr ((isotopic_toSurface_iff _ _).1 h)))

end Published2.SkeinCategory.IsotopySanity
