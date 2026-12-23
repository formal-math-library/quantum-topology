/-
Tests for twists of dimension 1|1.
-/
import Canon.Supergeometry.EuclideanLine.Twist
import Canon.Lemmas.Supergeometry.DomainPoints
import Canon.Lemmas.Supergeometry.FreeFamily
import Canon.Lemmas.Supergeometry.GermPullback
import Canon.Lemmas.Supergeometry.Line.ClosedFamily
import Canon.Lemmas.Supergeometry.Line.EmptyOver
import Canon.Lemmas.Supergeometry.Line.GluedOver
import Canon.Lemmas.Supergeometry.Line.LabelPoint
import Canon.Lemmas.Supergeometry.Line.MapValues
import Canon.Lemmas.Supergeometry.Line.OverPoint
import Canon.Lemmas.Supergeometry.Line.PartTwist
import Canon.Lemmas.Supergeometry.Line.Partition
import Canon.Lemmas.Supergeometry.Line.PulledLine
import Canon.Lemmas.Supergeometry.Line.TwistDuality
import Canon.Lemmas.Supergeometry.Line.UnionOver
import Canon.Lemmas.Supergeometry.Line.Untwisted

/-!
# Tests for twists of dimension 1|1

The tensor product of row vectors and column vectors over the matrices is the family of functions,
that of an algebra and a module over the algebra is the module, and tensor products over an algebra
are unique.  The constant twist exists, twists that give a point the algebra `ℝ^n`, and twists that
are zero on a part of the target `X`; no twist has rank two everywhere, and the algebra of the empty
object is never zero.  A twist that is zero on an object is zero on all bordisms that are glued
along it, and gluing along objects with empty core gives tensor products over the functions.  The
sections over the identity bordism of an object form an algebra, whose unit is kept by disjoint
union, and those over a bordism a bimodule over the algebras of its ends; gluing and the maps of
bordisms respect these actions.  Maps of bordisms over one parameter space induce isomorphisms,
inverse maps inverse ones.  Exchanging two copies of a bordism exchanges the factors, with a sign,
three parts may be put in reverse order, and an empty part changes nothing.  Pullbacks of free
families are free, and over an ordinary domain the isometry `θ ↦ -θ` of a point acts on its algebra
by the grading involution.

Circles with a smooth map to `X` are bordisms over `X`, and any two of them have a disjoint union.
The maps of the objects are restrictions of the map of the bordism, also after gluing and disjoint
union.  Families of points are pulled back along all morphisms of superdomains.  Any two bordisms
over `X` with a common object can be glued, and what is glued from them is unique up to exactly one
isomorphism.  Up to isomorphism the maps of the objects respect the maps to `X` not only near the
cores.  The lengths of glued intervals add, and the core of a disjoint union is the disjoint union
of the cores.
-/

noncomputable section

namespace Supermanifold

open TopologicalSpace Set ModuleSheaf LineBordism.Over
open scoped Manifold ContDiff

namespace LineTwistSanity

/-- The tensor product of row vectors and column vectors over the matrices is the family of
functions. -/
theorem isTensorOver_pairing : ∀ (S : Supermanifold.{0}) (n : ℕ),
    (pairing : Bilinear (freeFamily S (Fin (n + 1))) _ _).IsTensorOver rowMul mulColumn :=
  fun _ _ => ⟨fun _ => pairing_rowMul, fun _ b hb => existsUnique_pairing b hb⟩

/-- The matrices are the tensor product of two families of vectors over the functions, but not over
the matrices. -/
theorem not_isTensorOver_outer : ∀ (S : Supermanifold.{0}) [Nonempty S.space],
    ¬ (outer : Bilinear (freeFamily S (Fin 2)) (freeFamily S (Fin 2)) _).IsTensorOver
      rowMul mulColumn := by
  intro S hS h
  have := (S.evalAt (U := ⊤) ⟨hS.some, trivial⟩).toRingHom.domain_nontrivial
  have e := h.1 ⊤ (basisSection 0) (basisSection (0, 1)) (basisSection 1)
  rw [rowMul_basisSection, mulColumn_basisSection, if_pos rfl, outer_basisSection (1, 1),
    outer_basisSection (0, 0)] at e
  have e' : (Pi.single (1, 1) (1 : S.functions ⊤) : Fin 2 × Fin 2 → S.functions ⊤) (0, 0) =
    (Pi.single (0, 0) (1 : S.functions ⊤) : Fin 2 × Fin 2 → S.functions ⊤) (0, 0) :=
      congrFun e (0, 0)
  simp at e'

/-- The tensor product of an algebra and a module over the algebra is the module. -/
theorem isTensorOver_action : ∀ (S : Supermanifold.{0}) (A V : ModuleSheaf S) (m : Bilinear A A A)
    (l : Bilinear A V V) (e : A.sections ⊤), A.parity ⊤ e = e →
    (∀ U x, m.app U (A.restrict le_top e) x = x) → (∀ U y, l.app U (A.restrict le_top e) y = y) →
    (∀ U x a y, l.app U (m.app U x a) y = l.app U x (l.app U a y)) → l.IsTensorOver m l := by
  intro S A V m l e he hm hl ha
  refine ⟨ha, fun W b hb => ⟨b.applyLeft he, fun U x y => ?_,
    fun L hL => Operator.ext (funext fun U => LinearMap.ext fun y => ?_)⟩⟩
  · exact (hb U _ x y).symm.trans (congrArg (b.app U · y) (hm U x))
  · exact (congrArg (L.app U) (hl U y).symm).trans (hL U _ y)

/-- Two tensor products over the same algebra are isomorphic. -/
theorem isTensorOver_unique : ∀ (S : Supermanifold.{0}) (A V V' W W' : ModuleSheaf S)
    (r : Bilinear V A V) (l : Bilinear A V' V') (m : Bilinear V V' W) (m' : Bilinear V V' W'),
    m.IsTensorOver r l → m'.IsTensorOver r l →
      ∃ L : Operator W W', (∀ U, Function.Bijective (L.app U)) ∧
        ∀ U x y, L.app U (m.app U x y) = m'.app U x y := by
  intro S A V V' W W' r l m m' h h'
  obtain ⟨L, hL, -⟩ := h.2 W' m' h'.1
  obtain ⟨L', hL', -⟩ := h'.2 W m h.1
  have e : L'.comp L = .id W := (h.2 W m h.1).unique
    (fun U x y => (congrArg (L'.app U) (hL U x y)).trans (hL' U x y)) fun _ _ _ => rfl
  have e' : L.comp L' = .id W' := (h'.2 W' m' h'.1).unique
    (fun U x y => (congrArg (L.app U) (hL' U x y)).trans (hL U x y)) fun _ _ _ => rfl
  exact ⟨L, fun U => Function.bijective_iff_has_inverse.2 ⟨L'.app U,
    fun x => congrArg (fun L : Operator W W => L.app U x) e,
    fun x => congrArg (fun L : Operator W' W' => L.app U x) e'⟩, hL⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X]

/-- The constant twist: every bordism has the functions on the parameter space. -/
theorem exists_constant : ∃ T : LineTwist.{0} I X, ∀ {S : Supermanifold.{0}}
    {A₀ A₁ : LineObject.Over I X S} (B : LineBordism.Over A₀ A₁),
      ∃ e : Operator (functionsSheaf S) (T.obj B), ∀ U, Function.Bijective (e.app U) :=
  ⟨constantTwist I X, fun _ => ⟨.id _, fun _ => Function.bijective_id⟩⟩

/-- For every `n` there is a twist that gives every point of the line an algebra with a basis of `n`
orthogonal idempotents. -/
theorem exists_idempotents (n : ℕ) : ∃ T : LineTwist.{0} I X, ∀ (p q : ℕ)
    (V : Opens (EuclideanSpace ℝ (Fin p))) (u : MapToManifold I X (line q V).total),
    let B := refl (⟨line q V, u⟩ : LineObject.Over I X _)
    ∃ e : Fin n → (T.obj B).sections ⊤,
      (∀ g : Gluing B B B, g.second = .id _ →
        ∀ i j, (T.glue g).app ⊤ (e i) (e j) = if i = j then e i else 0) ∧
      ∀ x, ∃! a : Fin n → (superDomain p q V).functions ⊤, ∑ i, a i • e i = x := by
  refine ⟨labelTwist (Fin n) I X, fun p q V u => ?_⟩
  obtain ⟨e, he, h⟩ := Supermanifold.exists_idempotents (.refl _) ⟨line q V, u⟩
    (connectedSpace_line q V)
  refine ⟨e, fun g hg => ?_, fun x => ?_⟩
  · obtain rfl := Gluing.eq_reflLeft hg
    exact h
  have := (he.bijective le_rfl).existsUnique x
  simpa only [Fintype.linearCombination_apply, ModuleSheaf.restrict_refl] using this

/-- For a closed and open part `P` of the target there is a twist that gives a point of the line,
mapped to a point of `P`, the functions on the parameter space, and zero if it is mapped to another
point. -/
theorem exists_part (P : Clopens X) : ∃ T : LineTwist.{0} I X, ∀ (p q : ℕ)
    (V : Opens (EuclideanSpace ℝ (Fin p))) (x : X),
    let B := refl (⟨line q V, LineWitness.constant I _ x⟩ : LineObject.Over I X _)
    (x ∈ P → ∃ e : Operator (functionsSheaf _) (T.obj B), ∀ U, Function.Bijective (e.app U)) ∧
      (x ∉ P → ∀ U, Subsingleton ((T.obj B).sections U)) := by
  refine ⟨partTwist I P, fun p q V x => ⟨fun hx => ?_, fun hx U => ?_⟩⟩
  · exact ⟨(functionsSheaf _).cutOut le_rfl, fun U => bijective_cutOut (within_const hx) U⟩
  · refine subsingleton_cutFunctions (eq_bot_iff.2 fun s hs => ?_) U
    obtain ⟨y, hy, rfl⟩ := exists_zero (q := q) s
    exact hx (MapToManifold.mem_preimage_constant.1 (mem_within.1 hs
      ⟨y, (LineBordism.core_refl (line q V)).superset hy⟩
        (Subtype.ext (domainProj_apply (fun _ h => h) y))))

/-- The units of the algebras are even. -/
theorem parity_one (T : LineTwist.{0} I X) (S : Supermanifold.{0}) (A : LineObject.Over I X S) :
    (T.obj (refl A)).parity ⊤ (T.one A) = T.one A :=
  (T.map_flip (refl A).flip rfl ⊤ _).symm.trans (T.map_one _)

/-- The algebra of the empty object over a nonempty parameter space is not zero. -/
theorem one_ne_zero (T : LineTwist.{0} I X) (S : Supermanifold.{0}) [Nonempty S.space] :
    T.one (⟨emptyObject S, default⟩ : LineObject.Over I X S) ≠ 0 := by
  intro h
  have := (S.evalAt (U := ⊤) ⟨Classical.arbitrary _, trivial⟩).toRingHom.domain_nontrivial
  let := functionsTopology S ⊤
  have e := (T.isFreeOn_one ⟨emptyObject S, default⟩ inferInstance ⊤).injective
  refine zero_ne_one (@e (0 : S.functions ⊤) (1 : S.functions ⊤) ?_)
  simp [h]

/-- No twist gives every bordism a free family of rank two. -/
theorem not_exists_rank_two : ¬ ∃ T : LineTwist.{0} I X, ∀ {S : Supermanifold.{0}}
    {A₀ A₁ : LineObject.Over I X S} (B : LineBordism.Over A₀ A₁),
      ∃ e : Operator (freeFamily S (Fin 2)) (T.obj B), ∀ U, Function.Bijective (e.app U) := by
  rintro ⟨T, hT⟩
  let S := superDomain 0 0 ⊤
  have : Subsingleton S.space :=
    inferInstanceAs (Subsingleton (⊤ : Opens (EuclideanSpace ℝ (Fin 0))))
  have := (S.evalAt (U := ⊤) ⟨⟨0, trivial⟩, trivial⟩).toRingHom.domain_nontrivial
  let := functionsTopology S ⊤
  let A : LineObject.Over I X S := ⟨emptyObject S, default⟩
  obtain ⟨L, hL⟩ := hT (refl A)
  let u := (T.obj (refl A)).restrict (le_top : ⊤ ≤ ⊤) (T.one A)
  have hu (i : Fin 2) : ∃ r : ℝ, r • u = L.app ⊤ (basisSection i) := by
    obtain ⟨a, ha⟩ := (T.isFreeOn_one A inferInstance ⊤).surjective (L.app ⊤ (basisSection i))
    obtain ⟨r, rfl⟩ := exists_eq_algebraMap (S := S) rfl a
    exact ⟨r, (algebraMap_smul (S.functions ⊤) r u).symm.trans ha⟩
  obtain ⟨a, ha⟩ := hu 0
  obtain ⟨b, hb⟩ := hu 1
  have e : b • basisSection 0 - a • basisSection 1 = (0 : (freeFamily S (Fin 2)).sections ⊤) :=
    (hL ⊤).1 (by rw [map_sub, map_smul, map_smul, ← ha, ← hb, smul_smul, smul_smul, mul_comm,
      sub_self, map_zero])
  have e₁ : b • (0 : S.functions ⊤) - a • 1 = 0 := congrFun e 1
  have e₀ : a = 0 := by simpa using e₁
  have e₂ : basisSection 0 = (0 : (freeFamily S (Fin 2)).sections ⊤) :=
    (hL ⊤).1 (by rw [← ha, e₀, zero_smul, map_zero])
  have e₃ : (1 : S.functions ⊤) = 0 := congrFun e₂ 0
  exact _root_.one_ne_zero e₃

variable {S : Supermanifold.{0}} {A₀ A₁ A₂ : LineObject.Over I X S}

/-- The family of a glued bordism is zero if the algebra of the object in the middle is. -/
theorem subsingleton_glue (T : LineTwist.{0} I X) {B₁ : LineBordism.Over A₀ A₁}
    {B₂ : LineBordism.Over A₁ A₂} {B : LineBordism.Over A₀ A₂} (g : Gluing B₁ B₂ B)
    (h : T.one A₁ = 0) (U : Opens S.space) : Subsingleton ((T.obj B).sections U) := by
  have h₁ : ∀ U (y : (T.obj B₁).sections U), y = 0 := fun U y => by
    rw [← T.one_glue (.reflRight B₁) rfl U y, h, map_zero, map_zero, LinearMap.zero_apply]
  have hg := T.isTensorOver_glue g (.reflLeft B₂) (.reflRight B₁) rfl rfl
  have e := (hg.2 _ _ hg.1).unique (y₁ := .id _)
    (y₂ := ⟨fun _ => 0, fun _ => continuous_const, fun _ _ => (map_zero _).symm,
      fun _ _ _ => (smul_zero _).symm, fun _ _ => (map_zero _).symm⟩)
    (fun _ _ _ => rfl) fun U x y => by
      rw [h₁ U y, map_zero]
      rfl
  exact ⟨fun x y => ((congrArg (fun L : Operator _ _ => L.app U x) e).trans
    (congrArg (fun L : Operator _ _ => L.app U y) e).symm)⟩

/-- The family of a bordism that is glued along an object with empty core is the tensor product of
the families of the two pieces over the functions. -/
theorem isTensor_glue (T : LineTwist.{0} I X) {B₁ : LineBordism.Over A₀ A₁}
    {B₂ : LineBordism.Over A₁ A₂} {B : LineBordism.Over A₀ A₂} (g : Gluing B₁ B₂ B)
    (h : IsEmpty A₁.1.core.space) : (T.glue g).IsTensor := by
  intro W b
  refine (T.isTensorOver_glue g (.reflLeft B₂) (.reflRight B₁) rfl rfl).2 W b fun U x a y => ?_
  let := functionsTopology S U
  obtain ⟨c, rfl⟩ := (T.isFreeOn_one A₁ h U).surjective a
  have hy := ((T.glue (.reflRight B₁)).app_smul_left U c _ y).trans
    (congrArg (c • ·) (T.one_glue _ rfl U y))
  have hx := T.glue_one (.reflLeft B₂) rfl U
  refine (congrArg (b.app U · y) ((T.glue (.reflLeft B₂)).app_smul_right U c x _)).trans ?_
  rw [hx, hx, map_add, LinearMap.add_apply, b.app_smul_left, b.app_smul_left, ← b.app_smul_right]
  exact congrArg (b.app U x) hy.symm

/-- The sections over the identity bordism of an object form an algebra. -/
theorem exists_ring (T : LineTwist.{0} I X) (A : LineObject.Over I X S)
    (g : Gluing (refl A) (refl A) (refl A)) (hg : g.first = .id _) (U : Opens S.space) :
    ∃ (R : Type) (_ : Ring R) (e : R ≃+ (T.obj (refl A)).sections U),
      e 1 = (T.obj (refl A)).restrict le_top (T.one A) ∧
        ∀ x y, e (x * y) = (T.glue g).app U (e x) (e y) := by
  obtain rfl := Gluing.eq_reflRight hg
  have hg' : (Gluing.reflRight (refl A)).second = .id _ :=
    Germ.ofSubset_comp_ofSubset (LineBordism.core_refl A.1).subset
      (LineBordism.core_refl A.1).superset
  let m := (T.glue (.reflRight (refl A))).app U
  let R : Ring ((T.obj (refl A)).sections U) :=
    { (inferInstance : AddCommGroup ((T.obj (refl A)).sections U)) with
      mul := fun x y => m x y
      one := (T.obj (refl A)).restrict le_top (T.one A)
      zero_mul := fun y => congrArg (· y) (map_zero m)
      mul_zero := fun x => map_zero (m x)
      left_distrib := fun x => map_add (m x)
      right_distrib := fun x y z => congrArg (· z) (map_add m x y)
      mul_assoc := (T.isTensorOver_glue _ _ _ hg' rfl).1 U
      one_mul := T.one_glue _ rfl U
      mul_one := T.glue_one _ hg' U }
  exact ⟨_, R, .refl _, rfl, fun _ _ => rfl⟩

/-- The sections over a bordism form a bimodule over the algebras of its two ends. -/
theorem exists_bimodule (T : LineTwist.{0} I X) (B : LineBordism.Over A₀ A₁) (U : Opens S.space) :
    ∃ (R₀ R₁ : Type) (_ : Ring R₀) (_ : Ring R₁) (e₀ : R₀ ≃+ (T.obj (refl A₀)).sections U)
      (e₁ : R₁ ≃+ (T.obj (refl A₁)).sections U) (_ : Module R₁ ((T.obj B).sections U))
      (_ : Module R₀ᵐᵒᵖ ((T.obj B).sections U)),
      (∀ a b, e₀ (a * b) = (T.glue (.reflRight (refl A₀))).app U (e₀ a) (e₀ b)) ∧
      (∀ a b, e₁ (a * b) = (T.glue (.reflRight (refl A₁))).app U (e₁ a) (e₁ b)) ∧
      (∀ a x, a • x = (T.glue (.reflRight B)).app U (e₁ a) x) ∧
      (∀ b x, MulOpposite.op b • x = (T.glue (.reflLeft B)).app U x (e₀ b)) ∧
      SMulCommClass R₁ R₀ᵐᵒᵖ ((T.obj B).sections U) := by
  obtain ⟨R₀, _, e₀, h₀, m₀⟩ := exists_ring T A₀ (.reflRight _) rfl U
  obtain ⟨R₁, _, e₁, h₁, m₁⟩ := exists_ring T A₁ (.reflRight _) rfl U
  have hg (A : LineObject.Over I X S) : (Gluing.reflRight (refl A)).second = .id _ :=
    Germ.ofSubset_comp_ofSubset (LineBordism.core_refl A.1).subset
      (LineBordism.core_refl A.1).superset
  let l := (T.glue (.reflRight B)).app U
  let r := (T.glue (.reflLeft B)).app U
  let M₁ : Module R₁ ((T.obj B).sections U) :=
    { smul := fun a x => l (e₁ a) x
      one_smul := fun x => (congrArg (l · x) h₁).trans (T.one_glue _ rfl U x)
      mul_smul := fun a b x => (congrArg (l · x) (m₁ a b)).trans
        ((T.isTensorOver_glue (.reflRight B) _ _ (hg _) rfl).1 U _ _ x)
      smul_zero := fun a => map_zero (l (e₁ a))
      smul_add := fun a => map_add (l (e₁ a))
      add_smul := fun a b x => congrArg (· x) ((congrArg l (map_add e₁ a b)).trans (map_add l _ _))
      zero_smul := fun x => congrArg (· x) ((congrArg l (map_zero e₁)).trans (map_zero l)) }
  let M₀ : Module R₀ᵐᵒᵖ ((T.obj B).sections U) :=
    { smul := fun b x => r x (e₀ b.unop)
      one_smul := fun x => (congrArg (r x) h₀).trans (T.glue_one _ rfl U x)
      mul_smul := fun a b x => (congrArg (r x) (m₀ b.unop a.unop)).trans
        ((T.isTensorOver_glue (.reflLeft B) _ _ rfl rfl).1 U x _ _).symm
      smul_zero := fun a => congrArg (· (e₀ a.unop)) (map_zero r)
      smul_add := fun a x y => congrArg (· (e₀ a.unop)) (map_add r x y)
      add_smul := fun a b x => (congrArg (r x) (map_add e₀ _ _)).trans (map_add (r x) _ _)
      zero_smul := fun x => (congrArg (r x) (map_zero e₀)).trans (map_zero (r x)) }
  exact ⟨R₀, R₁, _, _, e₀, e₁, M₁, M₀, m₀, m₁, fun _ _ => rfl, fun _ _ => rfl, ⟨fun a b x =>
    T.glue_assoc (.reflLeft B) (.reflRight B) (.reflRight B) (.reflLeft B) (Germ.id_comp _) rfl
      (Germ.id_comp _).symm U _ x _⟩⟩

/-- The family of a glued bordism is the tensor product of those of the pieces as a bimodule:
gluing commutes with the actions of the algebras of the outer ends. -/
theorem glue_act (T : LineTwist.{0} I X) {B₁ : LineBordism.Over A₀ A₁}
    {B₂ : LineBordism.Over A₁ A₂} {B : LineBordism.Over A₀ A₂} (g : Gluing B₁ B₂ B)
    (U : Opens S.space) (x : (T.obj B₂).sections U) (y : (T.obj B₁).sections U) :
    (∀ a, (T.glue g).app U ((T.glue (.reflRight B₂)).app U a x) y =
      (T.glue (.reflRight B)).app U a ((T.glue g).app U x y)) ∧
      ∀ b, (T.glue g).app U x ((T.glue (.reflLeft B₁)).app U y b) =
        (T.glue (.reflLeft B)).app U ((T.glue g).app U x y) b := by
  refine ⟨fun a => (T.glue_assoc g (.reflRight B) (.reflRight B₂) g g.first.id_comp
    (g.second.id_comp.trans g.second.comp_id.symm) ?_ U y x a).symm,
    fun b => T.glue_assoc (.reflLeft B₁) g g (.reflLeft B) ?_
      (g.first.comp_id.trans g.first.id_comp.symm) g.second.id_comp.symm U b y x⟩
  · exact (congrArg (Germ.comp · (.ofSubset (LineBordism.core_refl A₂.1).subset))
      g.isGluing.2.1.2.1).symm.trans (Germ.comp_assoc _ _ _)
  · exact (Germ.comp_assoc _ _ _).symm.trans (congrArg
      (Germ.comp · (.ofSubset (LineBordism.core_refl A₀.1).subset)) g.isGluing.2.1.1)

/-- Maps of bordisms, over any morphism of parameter spaces, are compatible with the actions of the
algebras of the ends. -/
theorem map_act (T : LineTwist.{0} I X) {S' : Supermanifold.{0}} {f : Hom S' S}
    {A₀' A₁' : LineObject.Over I X S'} {B' : LineBordism.Over A₀' A₁'}
    {B : LineBordism.Over A₀ A₁} (φ : Map f B' B) (U : Opens S.space) (x : (T.obj B).sections U) :
    (∀ a, (T.map φ).app U ((T.glue (.reflRight B)).app U a x) =
      (T.glue (.reflRight B')).app _ ((T.map φ.target).app U a) ((T.map φ).app U x)) ∧
      ∀ b, (T.map φ).app U ((T.glue (.reflLeft B)).app U x b) =
        (T.glue (.reflLeft B')).app _ ((T.map φ).app U x) ((T.map φ.source).app U b) := by
  refine ⟨fun a => T.map_glue (.reflRight B') (.reflRight B) φ φ.target φ
    (φ.onFamily.comp_id.trans φ.onFamily.id_comp.symm) ?_ U a x,
    fun b => T.map_glue (.reflLeft B') (.reflLeft B) φ.source φ φ ?_
      (φ.onFamily.comp_id.trans φ.onFamily.id_comp.symm) U x b⟩
  · exact LineBordism.Map.comp_onFamily_ofObject φ.outgoing_comp
  · exact LineBordism.Map.comp_onFamily_ofObject φ.incoming_comp

/-- Maps of bordisms over one parameter space induce isomorphisms. -/
theorem bijective_map (T : LineTwist.{0} I X) {A₀' A₁' : LineObject.Over I X S}
    {B' : LineBordism.Over A₀' A₁'} {B : LineBordism.Over A₀ A₁} (φ : Map (.id S) B' B)
    (U : Opens S.space) : Function.Bijective ((T.map φ).app U) := by
  obtain ⟨L, hL, -⟩ := T.isPullback_map φ (T.obj B)
    ⟨fun _ => .id _, fun _ => continuous_id, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  let φ' : Operator (T.obj B) (T.obj B') :=
    { app := fun U =>
        { (T.map φ).app U with
          map_smul' := fun r x => by
            have h := (T.map φ).app_smul U (algebraMap ℝ _ r) x
            rw [algebraMap_smul] at h
            exact h.trans (algebraMap_smul (M := (T.obj B').sections U) (S.functions U) r _) }
      continuous := (T.map φ).continuous
      natural := (T.map φ).natural
      map_smul := (T.map φ).app_smul
      map_parity := (T.map φ).app_parity }
  have e : φ'.comp L = .id _ := (T.isPullback_map φ _ (T.map φ)).unique
    (fun U x => congrArg ((T.map φ).app U) (hL U x)) fun _ _ => rfl
  exact Function.bijective_iff_has_inverse.2 ⟨L.app U, hL U,
    fun x => congrArg (fun L : Operator (T.obj B') (T.obj B') => L.app U x) e⟩

/-- Inverse maps of bordisms induce inverse maps of the families. -/
theorem map_map_of_comp_eq_id (T : LineTwist.{0} I X) {A₀' A₁' : LineObject.Over I X S}
    {B' : LineBordism.Over A₀' A₁'} {B : LineBordism.Over A₀ A₁} (φ : Map (.id S) B' B)
    (ψ : Map (.id S) B B') (h : φ.toMap.comp ψ.toMap = .id _) (U : Opens S.space)
    (x : (T.obj B).sections U) : (T.map ψ).app U ((T.map φ).app U x) = x :=
  (T.map_comp φ ψ (.id B) h.symm U x).symm.trans (T.map_id _ rfl U x)

/-- If the family of a bordism is free on an even section, then that of each pullback of the bordism
is free on the section that is pulled back. -/
theorem isFreeOn_map (T : LineTwist.{0} I X) {S' : Supermanifold.{0}} {f : Hom S' S}
    {A₀' A₁' : LineObject.Over I X S'} {B' : LineBordism.Over A₀' A₁'}
    {B : LineBordism.Over A₀ A₁} (φ : Map f B' B) {e : (T.obj B).sections ⊤}
    (he : (T.obj B).IsFreeOn e) (hp : (T.obj B).parity ⊤ e = e) :
    (T.obj B').IsFreeOn ((T.map φ).app ⊤ e) := by
  let K := he.coordinateOperator hp
  obtain ⟨M, hM, -⟩ := T.isPullback_map φ (functionsSheaf S')
    { app := fun U => ((pullbackMap f).app U).comp (K.app U).toAddMonoidHom
      continuous := fun U => ((pullbackMap f).continuous U).comp (K.continuous U)
      natural := fun h x => (congrArg _ (K.natural h x)).trans ((pullbackMap f).natural h _)
      app_smul := fun U a x =>
        (congrArg _ (K.map_smul U a x)).trans ((pullbackMap f).app_smul U a _)
      app_parity := fun U x =>
        (congrArg _ (K.map_parity U x)).trans ((pullbackMap f).app_parity U _) }
  let L := smulOperator (T.obj B') ((T.map φ).app ⊤ e)
    (((T.map φ).app_parity ⊤ e).symm.trans (congrArg ((T.map φ).app ⊤) hp))
  have h₁ : L.comp M = .id _ := (T.isPullback_map φ _ (T.map φ)).unique
    (fun U x => (congrArg (L.app _) (hM U x)).trans ?_) fun _ _ => rfl
  · have h₂ : M.app ⊤ ((T.map φ).app ⊤ e) = (1 : S'.functions ⊤) := by
      refine (hM ⊤ e).trans ((congrArg ((pullbackMap f).app ⊤) ?_).trans (pullbackMap_one f ⊤))
      refine (he.bijective ⊤).1 ((he.coordinate_smul e).trans ?_)
      exact ((one_smul _ _).trans ((T.obj B).restrict_refl ⊤ e)).symm
    intro U
    let := functionsTopology S' U
    refine isHomeomorph_iff_exists_inverse.2 ⟨L.continuous U, M.app U, fun a => ?_,
      fun x => congrArg (fun L : Operator _ _ => L.app U x) h₁, M.continuous U⟩
    refine (M.map_smul U a _).trans ((congrArg (a * ·) ((M.natural le_top _).trans
      ((congrArg ((functionsSheaf S').restrict le_top) h₂).trans
        (map_one (S'.restrict le_top).toAlgHom)))).trans (mul_one a))
  · refine (congrArg (f.pullback U (he.coordinate.app U x) • ·)
      ((T.map φ).natural le_top e).symm).trans (((T.map φ).app_smul U _ _).symm.trans ?_)
    exact congrArg ((T.map φ).app U) (he.coordinate_smul x)

theorem parityHom_domain (p : ℕ) (V : Opens (EuclideanSpace ℝ (Fin p))) :
    parityHom (superDomain p 0 V) = .id _ := by
  have h : (parityHom (superDomain p 0 V)).pullback = (Hom.id (superDomain p 0 V)).pullback := by
    refine funext fun U => SuperCommAlgebra.Hom.ext (funext fun a => ?_)
    refine Subtype.ext (funext fun x => ?_)
    exact ExteriorAlgebra.induction (C := fun a => CliffordAlgebra.involute a = a)
      (fun r => AlgHom.commutes _ r)
      (fun v => by rw [Subsingleton.elim v 0, map_zero, map_zero])
      (fun _ _ ha hb => by rw [map_mul, ha, hb]) (fun _ _ ha hb => by rw [map_add, ha, hb]) _
  unfold parityHom Hom.id at h ⊢
  congr 1

/-- Over an ordinary domain the isometry `θ ↦ -θ` of a family of points acts on its algebra by the
grading involution. -/
theorem exists_map_reflection (T : LineTwist.{0} I X) (p : ℕ)
    (V : Opens (EuclideanSpace ℝ (Fin p))) (u : MapToManifold I X (line 0 V).total) :
    let B := refl (⟨line 0 V, u⟩ : LineObject.Over I X _)
    ∃ φ : Map (.id _) B B,
      Germ.IsPullback φ.onFamily (U := ⊤) (V := ⊤) (oddCoordinate (W := overOpens V) 0)
        (-(oddCoordinate (W := overOpens V) 0)) ∧
      ∀ U x, (T.map φ).app U x = (T.obj B).parity U x := by
  intro B
  have key : ∀ f, parityHom (superDomain p 0 V) = f → ∃ φ : Map f B B,
      Germ.IsPullback φ.onFamily (U := ⊤) (V := ⊤) (oddCoordinate (W := overOpens V) 0)
        (-(oddCoordinate (W := overOpens V) 0)) ∧
      ∀ U x, HEq ((T.map φ).app U x) ((T.obj B).parity U x) := by
    rintro _ rfl
    refine ⟨B.flip, ⟨_, rfl, ⊤, le_top, fun x _ => ⟨⟨x, trivial⟩, trivial, rfl⟩, subset_univ _, ?_⟩,
      fun U x => heq_of_eq (T.map_flip B.flip rfl U x)⟩
    refine ((line 0 V).total.restrict_refl ⊤ _).trans ?_
    refine (parity_oddCoordinate (p := p + 1) (q := 1) (W := overOpens V) (V := ⊤) 0).symm.trans ?_
    rfl
  obtain ⟨φ, h, h'⟩ := key _ (parityHom_domain p V)
  exact ⟨φ, h, fun U x => eq_of_heq (h' U x)⟩

/-- The unit of a disjoint union is the product of the units. -/
theorem union_one (T : LineTwist.{0} I X) {A A' A'' : LineObject.Over I X S}
    (w : Union (refl A) (refl A') (refl A'')) :
    (T.union w).app ⊤ (T.one A) (T.one A') = T.one A'' := by
  have hg (A : LineObject.Over I X S) : (Gluing.reflRight (refl A)).second = .id _ :=
    Germ.ofSubset_comp_ofSubset (LineBordism.core_refl A.1).subset
      (LineBordism.core_refl A.1).superset
  have hφ {A : LineObject.Over I X S}
      (φ : LineBordism.Map (.id S) (refl A).toLineBordism (refl A'').toLineBordism) :
      φ.onFamily.comp (Gluing.reflRight (refl A)).second =
        (Gluing.reflRight (refl A'')).second.comp φ.onFamily := by
    rw [hg, hg]
    exact (Germ.comp_id _).trans (Germ.id_comp _).symm
  have he : (T.obj (refl A'')).parity ⊤ ((T.union w).app ⊤ (T.one A) (T.one A')) =
      (T.union w).app ⊤ (T.one A) (T.one A') := by
    rw [(T.union w).app_parity, parity_one, parity_one]
  have e : (T.glue (.reflRight (refl A''))).applyLeft he = .id _ := by
    refine (T.isTensor_union w _ (T.union w)).unique (fun U x x' => ?_) fun _ _ _ => rfl
    have h : ∀ x p, (T.obj (refl A)).HasDegree x p →
        (T.glue (.reflRight (refl A''))).app U ((T.obj (refl A'')).restrict le_top
          ((T.union w).app ⊤ (T.one A) (T.one A'))) ((T.union w).app U x x') =
            (T.union w).app U x x' := fun x p hx => by
      have h := T.glue_union (.reflRight (refl A)) (.reflRight (refl A')) (.reflRight (refl A''))
        w w w ((Germ.comp_id _).trans (Germ.id_comp _).symm) (hφ w.left)
        ((Germ.comp_id _).trans (Germ.id_comp _).symm) (hφ w.right)
        U x x' ((T.obj (refl A)).restrict le_top (T.one A))
        ((T.obj (refl A')).restrict le_top (T.one A')) p 0 hx (by
          rw [HasDegree, ← ModuleSheaf.restrict_parity, parity_one, pow_zero, one_smul])
      rw [(T.union w).natural, mul_zero, pow_zero, one_smul] at h
      exact h.trans (congrArg₂ ((T.union w).app U · ·) (T.one_glue _ rfl U x)
        (T.one_glue _ rfl U x'))
    refine induction_parity (fun x hx => h x 0 ?_) (fun x hx => h x 1 ?_) (fun x y hx hy => ?_) x
    · rw [HasDegree, hx, pow_zero, one_smul]
    · rw [HasDegree, hx, pow_one, neg_one_smul]
    · rw [map_add, LinearMap.add_apply, map_add]
      exact congrArg₂ (· + ·) hx hy
  have h := T.glue_one (.reflRight (refl A'')) (hg A'') ⊤ ((T.union w).app ⊤ (T.one A) (T.one A'))
  have h' := congrArg (fun L : Operator _ _ => L.app ⊤ (T.one A'')) e
  rw [ModuleSheaf.restrict_refl] at h
  exact h.symm.trans ((congrArg ((T.glue _).app ⊤ · _)
    (ModuleSheaf.restrict_refl _ ⊤ _).symm).trans h')

/-- The order of the parts of a disjoint union may be exchanged. -/
theorem exists_union_symm {C₀ C₁ D₀ D₁ : LineObject.Over I X S} {B : LineBordism.Over A₀ A₁}
    {C : LineBordism.Over C₀ C₁} {D : LineBordism.Over D₀ D₁} (w : Union B C D) :
    ∃ w' : Union C B D, w'.left = w.right ∧ w'.right = w.left := by
  have e {α β γ : Type} {f : α → γ} {g : β → γ} (h : Function.Bijective (Sum.elim f g)) :
      Function.Bijective (Sum.elim g f) := by
    convert h.comp (Equiv.sumComm β α).bijective using 1
    ext (x | x) <;> rfl
  exact ⟨⟨w.right, w.left, ⟨e w.isUnion.1, e w.isUnion.2.1, e w.isUnion.2.2⟩, w.isOver_right,
    w.isOver_left⟩, rfl, rfl⟩

/-- Exchanging two copies of a bordism exchanges the factors, with the sign of the homogeneous
sections that pass each other. -/
theorem map_swap (T : LineTwist.{0} I X) {C₀ C₁ : LineObject.Over I X S}
    {B : LineBordism.Over A₀ A₁} {D : LineBordism.Over C₀ C₁} (w : Union B B D)
    (φ : Map (.id S) D D) (h : φ.toMap.comp w.left = w.right) (h' : φ.toMap.comp w.right = w.left)
    (U : Opens S.space) (x y : (T.obj B).sections U) (p q : ℕ) (hx : (T.obj B).HasDegree x p)
    (hy : (T.obj B).HasDegree y q) :
    (T.map φ).app U ((T.union w).app U x y) = (-1 : ℤ) ^ (p * q) • (T.union w).app U y x := by
  obtain ⟨w', e, e'⟩ := exists_union_symm w
  have hi (χ : LineBordism.Map (.id S) B.toLineBordism D.toLineBordism) : χ = χ.comp (.id _) :=
    (LineBordism.Map.ext χ.onFamily.comp_id (LineObject.Map.ext χ.onSource.germ.comp_id)
      (LineObject.Map.ext χ.onTarget.germ.comp_id)).symm
  refine (T.map_union w' w (.id B) (.id B) φ ((congrArg _ e).trans (h'.trans (hi _)))
    ((congrArg _ e').trans (h.trans (hi _))) U x y).trans ?_
  exact (congrArg₂ ((T.union w').app U · ·) (T.map_id (.id B) rfl U x)
    (T.map_id (.id B) rfl U y)).trans (T.union_comm w' w e e' U x y p q hx hy)

/-- The order of three disjoint parts may be reversed, with the sign of the homogeneous sections
that pass each other. -/
theorem union_reverse (T : LineTwist.{0} I X)
    {A₁ C₁ A₂ C₂ A₃ C₃ A C A' C' D₀ D₁ : LineObject.Over I X S} {B₁ : LineBordism.Over A₁ C₁}
    {B₂ : LineBordism.Over A₂ C₂} {B₃ : LineBordism.Over A₃ C₃} {B₁₂ : LineBordism.Over A C}
    {B₃₂ : LineBordism.Over A' C'} {B : LineBordism.Over D₀ D₁} (w : Union B₁ B₂ B₁₂)
    (w' : Union B₁₂ B₃ B) (v : Union B₃ B₂ B₃₂) (v' : Union B₃₂ B₁ B)
    (h₁ : w'.left.comp w.left = v'.right) (h₂ : w'.left.comp w.right = v'.left.comp v.right)
    (h₃ : w'.right = v'.left.comp v.left) (U : Opens S.space) (x y z) (p q r : ℕ)
    (hx : (T.obj B₁).HasDegree x p) (hy : (T.obj B₂).HasDegree y q)
    (hz : (T.obj B₃).HasDegree z r) :
    (T.union w').app U ((T.union w).app U x y) z =
      (-1 : ℤ) ^ (p * q + p * r + q * r) • (T.union v').app U ((T.union v).app U z y) x := by
  obtain ⟨u, hu, hu'⟩ := exists_union_symm v
  obtain ⟨u', hv, hv'⟩ := exists_union_symm v'
  have hyz : (T.obj B₃₂).HasDegree ((T.union u).app U y z) (q + r) := by
    refine ((T.union u).app_parity U y z).trans ?_
    rw [hy, hz, map_zsmul, map_zsmul, LinearMap.smul_apply, smul_smul, ← pow_add, add_comm]
  refine (T.union_assoc w w' u u' (h₁.trans hv.symm) (h₂.trans (congrArg₂ _ hv'.symm hu.symm))
    (h₃.trans (congrArg₂ _ hv'.symm hu'.symm)) U x y z).trans ?_
  rw [T.union_comm u' v' hv hv' U _ _ p (q + r) hx hyz, T.union_comm u v hu hu' U y z q r hy hz,
    map_zsmul, LinearMap.smul_apply, smul_smul, ← pow_add, mul_add]

/-- Adding an empty bordism on the right, like on the left, changes nothing. -/
theorem exists_map_union_one (T : LineTwist.{0} I X) {A C₀ C₁ : LineObject.Over I X S}
    {B : LineBordism.Over A₀ A₁} {C : LineBordism.Over C₀ C₁} (w : Union B (refl A) C)
    (hA : IsEmpty A.1.core.space) : ∃ φ : Map (.id S) B C, φ.toMap = w.left ∧
      ∀ U x, (T.map φ).app U ((T.union w).app U x ((T.obj (refl A)).restrict le_top (T.one A))) =
        x := by
  have hc : IsEmpty (refl A).core := isEmpty_coe_sort.2
    ((LineBordism.core_refl A.1).trans (range_eq_empty A.1.incl))
  have hr : IsEmpty (range A.1.incl) := isEmpty_coe_sort.2 (range_eq_empty A.1.incl)
  have key {M N : LineFamily S} {K : Set M.total.space} {L : Set N.total.space} {β : Type}
      [IsEmpty β] {g : Germ K L} {k : β → L} (h : Function.Bijective (Sum.elim g.toFun k))
      (hg : ∀ y, N.proj (g.toFun y).1 = M.proj y.1) :
      g.IsFibrewise M.proj N.proj (.id S) := fun s => by
    refine ⟨fun y hy => (hg y).trans hy, fun x _ y _ e => Sum.inl_injective
      (h.1 (a₁ := .inl x) (a₂ := .inl y) e), fun y hy => ?_⟩
    obtain ⟨x | x, rfl⟩ := h.2 y
    · exact ⟨x, (hg x).symm.trans hy, rfl⟩
    · exact isEmptyElim x
  let φ : Map (.id S) B C := ⟨w.left, ⟨key w.isUnion.1 w.left.onSource.proj_toFun,
    key w.isUnion.2.1 w.left.onTarget.proj_toFun, key w.isUnion.2.2 w.left.proj_toFun⟩,
    w.isOver_left⟩
  obtain ⟨w', h, h'⟩ := exists_union_symm w
  refine ⟨φ, rfl, fun U x => ?_⟩
  have h₀ : (T.obj (refl A)).HasDegree
      ((T.obj (refl A)).restrict (le_top : U ≤ ⊤) (T.one A)) 0 := by
    rw [HasDegree, ← ModuleSheaf.restrict_parity, parity_one, pow_zero, one_smul]
  refine Eq.trans (congrArg _ ?_) (T.one_union w' φ hA h'.symm U x)
  refine induction_parity (P := fun x => (T.union w).app U x _ = (T.union w').app U _ x)
    (fun x hx => ?_) (fun x hx => ?_) (fun x y hx hy => ?_) x
  · refine (T.union_comm w w' h'.symm h.symm U x _ 0 0 ?_ h₀).trans (one_smul _ _)
    rw [HasDegree, hx, pow_zero, one_smul]
  · refine (T.union_comm w w' h'.symm h.symm U x _ 1 0 ?_ h₀).trans (one_smul _ _)
    rw [HasDegree, hx, pow_one, neg_one_smul]
  · rw [map_add, LinearMap.add_apply, hx, hy, map_add]

section Over

variable {C₀ C₁ D₀ D₁ : LineObject.Over I X S}

/-- Every smooth map from a family of circles to `X` makes it a bordism over `X` between empty
objects. -/
theorem exists_closed (M : LineFamily S) (hM : IsProperMap M.proj)
    (u : MapToManifold I X M.total) : ∃ B : LineBordism.Over
      (⟨emptyObject S, default⟩ : LineObject.Over I X S) ⟨emptyObject S, default⟩,
      (⟨B.family, B.toTarget⟩ : Σ M : LineFamily S, MapToManifold I X M.total) = ⟨M, u⟩ :=
  ⟨⟨closedBordism M hM, u, Germ.isOver_of_isEmpty _ _ _, Germ.isOver_of_isEmpty _ _ _⟩, rfl⟩

/-- The identity bordism of an object `Y` is a bordism over `X` between `Y` with the map `u` and `Y`
with the map `v` if and only if `u` and `v` agree near the core. -/
theorem exists_refl_iff (Y : LineObject S) (u v : MapToManifold I X Y.total) :
    (∃ B : LineBordism.Over (⟨Y, u⟩ : LineObject.Over I X S) ⟨Y, v⟩, B.toLineBordism = Y.refl) ↔
      ∃ U : Opens Y.total.space, range Y.incl ⊆ U ∧
        u.comp (Y.total.incl U) = v.comp (Y.total.incl U) := by
  have h (U : Opens Y.total.space) : (LocalHom.ofHom (.id Y.total)).map.comp
    (Y.total.inclusion (le_top : U ≤ ⊤)) = Y.total.incl U := incl_comp_inclusion _
  constructor
  · rintro ⟨⟨B, w, h₀, h₁⟩, rfl⟩
    obtain ⟨U₀, h₀, hU₀, e₀⟩ := Germ.isOver_mk_iff.1 h₀
    obtain ⟨U₁, h₁, hU₁, e₁⟩ := Germ.isOver_mk_iff.1 h₁
    have k {U V : Opens Y.total.space} (hU : U ≤ V) {w u : MapToManifold I X Y.total}
        (e : w.comp (Y.total.incl V) = u.comp (Y.total.incl V)) :
        w.comp (Y.total.incl U) = u.comp (Y.total.incl U) := by
      rw [← incl_comp_inclusion hU, ← MapToManifold.comp_comp, e, MapToManifold.comp_comp]
    exact ⟨U₀ ⊓ U₁, subset_inter hU₀ hU₁,
      (k inf_le_left ((congrArg w.comp (h U₀)).symm.trans e₀)).symm.trans
        (k inf_le_right ((congrArg w.comp (h U₁)).symm.trans e₁))⟩
  · rintro ⟨U, hU, e⟩
    exact ⟨⟨Y.refl, u, ⟨_, rfl, rfl⟩, Germ.isOver_mk_iff.2
      ⟨U, le_top, hU, (congrArg u.comp (h U)).trans e⟩⟩, rfl⟩

/-- The map to `X` of a bordism sends the cores of the objects to the same points as the maps of the
objects. -/
theorem sendsTo_incoming (B : LineBordism.Over A₀ A₁) (x : X) :
    (∀ y, B.toTarget.SendsTo (B.incoming.toFun y).1 x ↔ A₀.2.SendsTo y.1 x) ∧
      ∀ y, B.toTarget.SendsTo (B.outgoing.toFun y).1 x ↔ A₁.2.SendsTo y.1 x :=
  ⟨B.isOver_incoming.sendsTo_iff, B.isOver_outgoing.sendsTo_iff⟩

/-- There is a map over `X` from the identity bordism of a nonempty object with the constant map to
`x` to the one with the constant map to `x'` if and only if `x = x'`. -/
theorem exists_map_constant_iff (Y : LineObject S) [Nonempty Y.core.space] (x x' : X) :
    Nonempty (Map (.id S) (refl (⟨Y, LineWitness.constant I _ x⟩ : LineObject.Over I X S))
      (refl ⟨Y, LineWitness.constant I _ x'⟩)) ↔ x = x' := by
  refine ⟨fun ⟨φ⟩ => ?_, by rintro rfl; exact ⟨.id _⟩⟩
  have : Nonempty (refl (⟨Y, LineWitness.constant I _ x⟩ : LineObject.Over I X S)).core :=
    ((LineBordism.core_refl Y).symm ▸ range_nonempty Y.incl).to_subtype
  exact Germ.isOver_constant_iff.1 φ.isOver

/-- The identity of an object `Y` is a map over `X` from its identity bordism with the map `u` to
the one with the map `v` if and only if `u` and `v` agree near the core. -/
theorem exists_map_refl_iff (Y : LineObject S) (u v : MapToManifold I X Y.total) :
    (∃ φ : Map (.id S) (refl (⟨Y, u⟩ : LineObject.Over I X S)) (refl ⟨Y, v⟩),
      φ.toMap = .id Y.refl) ↔ ∃ U : Opens Y.total.space, range Y.incl ⊆ U ∧
        u.comp (Y.total.incl U) = v.comp (Y.total.incl U) := by
  have h (U : Opens Y.total.space) : (LocalHom.ofHom (.id Y.total)).map.comp
    (Y.total.inclusion (le_top : U ≤ ⊤)) = Y.total.incl U := incl_comp_inclusion _
  have hc : Y.refl.core = range Y.incl := LineBordism.core_refl Y
  constructor
  · rintro ⟨⟨φ, -, ho⟩, rfl⟩
    obtain ⟨U, _, hU, e⟩ := Germ.isOver_mk_iff.1 ho
    exact ⟨U, hc ▸ hU, ((congrArg v.comp (h U)).symm.trans e).symm⟩
  · rintro ⟨U, hU, e⟩
    exact ⟨⟨.id Y.refl, (Map.id (refl (⟨Y, u⟩ : LineObject.Over I X S))).isFibrewise,
      Germ.isOver_mk_iff.2 ⟨U, le_top, hc ▸ hU, (congrArg v.comp (h U)).trans e.symm⟩⟩, rfl⟩

/-- The empty bordism has a map over `X` to a bordism if and only if that is empty. -/
theorem exists_map_empty_iff (B : LineBordism.Over A₀ A₁) :
    Nonempty (Map (.id S) (refl (⟨emptyObject S, default⟩ : LineObject.Over I X S)) B) ↔
      B.core = ∅ := by
  refine ⟨fun ⟨φ⟩ => eq_empty_of_forall_notMem fun y hy => ?_, fun h => ?_⟩
  · obtain ⟨x, -, -⟩ := (φ.isFibrewise.2.2 (B.family.proj y)).surjOn (a := ⟨y, hy⟩) rfl
    exact isEmptyElim (α := (refl (emptyOver I X S)).core) x
  · have : IsEmpty B.core := isEmpty_coe_sort.2 h
    exact ⟨(default : Map (.id S) (refl (emptyOver I X S)) B)⟩

/-- **Pullbacks.**  Over every morphism `f` of superdomains, bijective or not, the family of points
over its source has a map to the family of points over its target, for every map of this to `X`. -/
theorem exists_map_line {p p' q q' : ℕ} {W : Opens (EuclideanSpace ℝ (Fin p))}
    {W' : Opens (EuclideanSpace ℝ (Fin p'))} (f : Hom (superDomain p' q' W') (superDomain p q W))
    (u : MapToManifold I X (line q W).total) : ∃ u', Nonempty (Map f
      (refl (⟨line q' W', u'⟩ : LineObject.Over I X _)) (refl ⟨line q W, u⟩)) :=
  ⟨_, ⟨FurtherNotions.PulledLine.mapOver f u⟩⟩

/-- Any two bordisms over `X` with a common object can be glued. -/
theorem exists_gluing (B₁ : LineBordism.Over A₀ A₁) (B₂ : LineBordism.Over A₁ A₂) :
    ∃ B : LineBordism.Over A₀ A₂, Nonempty (Gluing B₁ B₂ B) :=
  LineBordism.Over.exists_gluing B₁ B₂

/-- Bordisms over `X` that are glued from the same bordisms are isomorphic, by exactly one map that
is the identity of the ends and compatible with the maps of the parts. -/
theorem existsUnique_map {B₁ : LineBordism.Over A₀ A₁} {B₂ : LineBordism.Over A₁ A₂}
    {B B' : LineBordism.Over A₀ A₂} (g : Gluing B₁ B₂ B) (g' : Gluing B₁ B₂ B') :
    ∃! φ : Map (.id S) B B', φ.onSource = .id A₀.1 ∧ φ.onTarget = .id A₂.1 ∧
      φ.onFamily.comp g.first = g'.first ∧ φ.onFamily.comp g.second = g'.second :=
  g.existsUnique_map g'

/-- The bordisms between two objects over `X` and their maps over the identity of the parameters
form a groupoid. -/
theorem exists_inverse {B B' : LineBordism.Over A₀ A₁} (φ : Map (.id S) B B')
    (h₀ : φ.onSource = .id A₀.1) (h₁ : φ.onTarget = .id A₁.1) :
    ∃ ψ : Map (.id S) B' B, φ.toMap.comp ψ.toMap = .id _ ∧ ψ.toMap.comp φ.toMap = .id _ :=
  φ.exists_inverse h₀ h₁

/-- After gluing the points of the two parts are sent to the same points of `X` as before. -/
theorem sendsTo_gluing {B₁ : LineBordism.Over A₀ A₁} {B₂ : LineBordism.Over A₁ A₂}
    {B : LineBordism.Over A₀ A₂} (g : Gluing B₁ B₂ B) (x : X) :
    (∀ y, B.toTarget.SendsTo (g.first.toFun y).1 x ↔ B₁.toTarget.SendsTo y.1 x) ∧
      ∀ y, B.toTarget.SendsTo (g.second.toFun y).1 x ↔ B₂.toTarget.SendsTo y.1 x :=
  ⟨g.isOver_first.sendsTo_iff, g.isOver_second.sendsTo_iff⟩

/-- A bordism that is glued from two empty ones is empty. -/
theorem exists_gluing_empty_iff {A : LineObject.Over I X S} [IsEmpty A.1.core.space]
    (B : LineBordism.Over A A) : Nonempty (Gluing (refl A) (refl A) B) ↔ B.core = ∅ := by
  refine ⟨fun ⟨g⟩ => eq_empty_of_forall_notMem fun x hx => ?_, fun h => ?_⟩
  · obtain ⟨y | y, -⟩ := g.isGluing.2.2.2 ⟨x, hx⟩
    · exact isEmptyElim y.1
    · exact isEmptyElim y
  · have : IsEmpty B.core := isEmpty_coe_sort.2 h
    exact ⟨⟨default, default, ⟨⟨⟨_, rfl, LineFamily.isIsometry_default _ _ _⟩,
      ⟨_, rfl, LineFamily.isIsometry_default _ _ _⟩⟩, ⟨Subsingleton.elim _ _,
        Subsingleton.elim _ _, Subsingleton.elim _ _⟩, .sumElim (fun x => isEmptyElim x.1)
          (fun x => isEmptyElim x) fun x => isEmptyElim x.1, fun x => isEmptyElim x⟩,
      Germ.isOver_of_isEmpty _ _ _, Germ.isOver_of_isEmpty _ _ _⟩⟩

open SuperCommAlgebra (LineIsometry) in
/-- **Lengths add.**  The intervals from zero to the points `a₁` and `a₂` of the super line, with
constant maps to `X`, are glued to the interval from zero to `a₂ * a₁`, whose length is the sum of
theirs, and to no other interval. -/
theorem exists_gluing_interval_iff {p q : ℕ} {W : Opens (EuclideanSpace ℝ (Fin p))}
    {a₁ a₂ a : LineIsometry ((superDomain p q W).functions ⊤)}
    (h₁ : ∀ s, 0 ≤ domainValue a₁.shift s) (h₂ : ∀ s, 0 ≤ domainValue a₂.shift s)
    (h : ∀ s, 0 ≤ domainValue a.shift s) (x : X) :
    let A : LineObject.Over I X _ := ⟨line q W, LineWitness.constant _ _ x⟩
    let B {b : LineIsometry _} (h : ∀ s, 0 ≤ domainValue b.shift s) : LineBordism.Over A A :=
      ⟨interval h, A.2, Germ.isOver_constant _ x, Germ.isOver_constant _ x⟩
    (Nonempty (Gluing (B h₁) (B h₂) (B h)) ↔ a = a₂ * a₁) ∧
      ∀ s, domainValue (a₂ * a₁).shift s = domainValue a₂.shift s + domainValue a₁.shift s := by
  refine ⟨⟨fun ⟨g⟩ => eq_mul_of_isGluing (h := h) (h₁ := h₁) (h₂ := h₂) g.isGluing, ?_⟩,
    domainValue_shift_mul⟩
  rintro rfl
  exact ⟨⟨_, _, isGluing_interval h₁ h₂ h, Germ.isOver_constant _ x, Germ.isOver_constant _ x⟩⟩

/-- Two bordisms over `X` have a disjoint union. -/
theorem exists_union (B : LineBordism.Over A₀ A₁) (C : LineBordism.Over C₀ C₁) :
    ∃ (D₀ D₁ : LineObject.Over I X S) (D : LineBordism.Over D₀ D₁), Nonempty (Union B C D) :=
  LineBordism.Over.exists_union B C

/-- In a disjoint union the points of the two parts are sent to the same points of `X` as before. -/
theorem sendsTo_union {B : LineBordism.Over A₀ A₁} {C : LineBordism.Over C₀ C₁}
    {D : LineBordism.Over D₀ D₁} (w : Union B C D) (x : X) :
    (∀ y, D.toTarget.SendsTo (w.left.onFamily.toFun y).1 x ↔ B.toTarget.SendsTo y.1 x) ∧
      ∀ y, D.toTarget.SendsTo (w.right.onFamily.toFun y).1 x ↔ C.toTarget.SendsTo y.1 x :=
  ⟨w.isOver_left.sendsTo_iff, w.isOver_right.sendsTo_iff⟩

/-- The core of a disjoint union of bordisms is the disjoint union of the two cores, and the same
holds for the incoming and the outgoing objects. -/
theorem nonempty_homeomorph_union {B : LineBordism.Over A₀ A₁} {C : LineBordism.Over C₀ C₁}
    {D : LineBordism.Over D₀ D₁} (w : Union B C D) :
    Nonempty (B.core ⊕ C.core ≃ₜ D.core) ∧
      Nonempty (A₀.1.core.space ⊕ C₀.1.core.space ≃ₜ D₀.1.core.space) ∧
        Nonempty (A₁.1.core.space ⊕ C₁.1.core.space ≃ₜ D₁.1.core.space) := by
  have key {Y Y' Z : LineFamily S} {K : Set Y.total.space} {K' : Set Y'.total.space}
      {L : Set Z.total.space} (hK : IsProperMap fun y : K => Y.proj y.1)
      (hK' : IsProperMap fun y : K' => Y'.proj y.1) {g : Germ K L} {g' : Germ K' L}
      (hg : ∀ y, Z.proj (g.toFun y).1 = Y.proj y.1)
      (hg' : ∀ y, Z.proj (g'.toFun y).1 = Y'.proj y.1)
      (h : Function.Bijective (Sum.elim g.toFun g'.toFun)) : Nonempty (K ⊕ K' ≃ₜ L) := by
    have hZ : Continuous fun z : L => Z.proj z.1 :=
      Z.proj.toContinuousMap.continuous.comp continuous_subtype_val
    refine ⟨(Equiv.ofBijective _ h).toHomeomorphOfContinuousClosed
      (g.continuous_toFun.sumElim g'.continuous_toFun) (.sumElim ?_ ?_)⟩
    · exact (isProperMap_of_comp_of_t2 g.continuous_toFun hZ
        ((congrArg IsProperMap (funext hg)).mpr hK)).isClosedMap
    · exact (isProperMap_of_comp_of_t2 g'.continuous_toFun hZ
        ((congrArg IsProperMap (funext hg')).mpr hK')).isClosedMap
  have hY (Y : LineObject S) : IsProperMap fun y : range Y.incl => Y.proj y.1 := by
    let e := Y.isEmbedding_incl.1.toHomeomorph
    refine (congrArg IsProperMap (funext fun x => ?_)).mp
      (Y.isProperMap_core.comp e.symm.isProperMap)
    exact congrArg (fun x : range Y.incl => Y.proj x.1) (e.apply_symm_apply x)
  have hc {Y Y' Z : LineObject S} {φ : LineObject.Map (.id S) Y Z}
      {φ' : LineObject.Map (.id S) Y' Z} (h : φ.IsUnion φ') :
      Nonempty (Y.core.space ⊕ Y'.core.space ≃ₜ Z.core.space) := by
    obtain ⟨e⟩ := key (hY Y) (hY Y') φ.proj_toFun φ'.proj_toFun h
    exact ⟨((Y.isEmbedding_incl.1.toHomeomorph.sumCongr Y'.isEmbedding_incl.1.toHomeomorph).trans
      e).trans Z.isEmbedding_incl.1.toHomeomorph.symm⟩
  exact ⟨key B.isProperMap_core C.isProperMap_core w.left.proj_toFun w.right.proj_toFun
    w.isUnion.2.2, hc w.isUnion.1, hc w.isUnion.2.1⟩

/-- A disjoint union with a connected core has an empty part. -/
theorem isEmpty_or_isEmpty {B : LineBordism.Over A₀ A₁} {C : LineBordism.Over C₀ C₁}
    {D : LineBordism.Over D₀ D₁} (w : Union B C D) (h : IsPreconnected D.core) :
    B.core = ∅ ∨ C.core = ∅ := by
  have : PreconnectedSpace D.core := isPreconnected_iff_preconnectedSpace.1 h
  have key {A A' : LineObject.Over I X S} {B : LineBordism.Over A A'}
      (φ : LineBordism.Map (.id S) B.toLineBordism D.toLineBordism) :
      IsClosed (range φ.onFamily.toFun) := by
    refine (isProperMap_of_comp_of_t2 (g := fun x : D.core => D.family.proj x)
      φ.onFamily.continuous_toFun ?_ ?_).isClosedMap.isClosed_range
    · exact D.family.proj.toContinuousMap.continuous.comp continuous_subtype_val
    · exact (congrArg IsProperMap (funext φ.proj_toFun)).mpr B.isProperMap_core
  have e : (range w.left.onFamily.toFun)ᶜ = range w.right.onFamily.toFun := by
    have h := image_compl_eq (s := range Sum.inl) w.isUnion.2.2
    rwa [compl_range_inl, ← range_comp, ← range_comp, eq_comm] at h
  have hc : IsClopen (range w.left.onFamily.toFun) :=
    ⟨key w.left, isClosed_compl_iff.1 (e ▸ key w.right)⟩
  rcases isClopen_iff.1 hc with h | h
  · exact .inl (isEmpty_coe_sort.1 (range_eq_empty_iff.1 h))
  · rw [h, compl_univ] at e
    exact .inr (isEmpty_coe_sort.1 (range_eq_empty_iff.1 e.symm))

/-- The morphism `φ` on the part of the open set `V` that it sends to the open set `U`. -/
def part {M N : Supermanifold.{0}} (φ : LocalHom M N) (V : Opens M.space) (U : Opens N.space) :
    LocalHom M (N.sub U) :=
  (LocalHom.toSub U).comp (φ.comp ⟨V, M.incl V⟩)

/-- The points of `V` that `φ` sends to `U`. -/
theorem mem_domain_part {M N : Supermanifold.{0}} {φ : LocalHom M N} {V : Opens M.space}
    {U : Opens N.space} {x : M.space} :
    x ∈ (part φ V U).domain ↔ x ∈ V ∧ ∃ h : x ∈ φ.domain, φ.map ⟨x, h⟩ ∈ U := by
  refine LocalHom.mem_domain_comp.trans ⟨fun ⟨h, h'⟩ => ?_, fun ⟨hV, h, h'⟩ => ?_⟩
  · obtain ⟨hV, h⟩ := LocalHom.mem_domain_comp.1 h
    exact ⟨hV, h, h'⟩
  · exact ⟨LocalHom.mem_domain_comp.2 ⟨hV, h⟩, h'⟩

/-- There it is `φ`. -/
theorem incl_comp_part {M N : Supermanifold.{0}} (φ : LocalHom M N) (V : Opens M.space)
    (U : Opens N.space) : (N.incl U).comp (part φ V U).map =
      φ.map.comp (M.inclusion fun _ h => (mem_domain_part.1 h).2.1) := by
  refine (incl_comp_lift _ _).trans ((LocalHom.comp_map_comp_inclusion φ ⟨V, M.incl V⟩ _
    (fun _ h => (mem_domain_part.1 h).1) fun x => (mem_domain_part.1 x.2).2.1).trans ?_)
  exact congrArg φ.map.comp (Hom.lift_congr (incl_comp_inclusion _) _ _)

theorem image_part {M N : Supermanifold.{0}} (φ : LocalHom M N) (V : Opens M.space)
    (U : Opens N.space) (A : Set M.space) :
    (part φ V U).image A = N.incl U ⁻¹' φ.image (V ∩ A) := by
  refine (LocalHom.image_toSub_comp U _ A).trans (congrArg (N.incl U ⁻¹' ·) ?_)
  refine (LocalHom.image_comp φ _ A).trans (congrArg φ.image (ext fun x => ?_))
  exact ⟨fun ⟨y, hy, e⟩ => e ▸ ⟨y.2, hy⟩, fun hx => ⟨⟨x, hx.1⟩, hx.2, rfl⟩⟩

theorem injOn_part {M N : Supermanifold.{0}} {φ : LocalHom M N} {V : Opens M.space}
    {U : Opens N.space} {A : Set M.space} (h : InjOn φ.map (Subtype.val ⁻¹' A)) :
    InjOn (part φ V U).map (Subtype.val ⁻¹' A) := fun x hx y hy e => by
  have k (x) : (part φ V U).map x = φ.map ⟨x.1, (mem_domain_part.1 x.2).2.1⟩ :=
    congrArg (fun f : Hom _ N => f x) (incl_comp_part φ V U)
  exact Subtype.ext (congrArg (fun z : φ.domain => z.1) (h (x₁ := ⟨x.1, _⟩) hx (x₂ := ⟨y.1, _⟩) hy
    ((k x).symm.trans ((congrArg Subtype.val e).trans (k y)))))

theorem agreeNear_part {M N : Supermanifold.{0}} {φ : LocalHom M N} {V : Opens M.space}
    {U : Opens N.space} {A : Set M.space} (hA : A ⊆ (part φ V U).domain) :
    φ.AgreeNear A ((LocalHom.ofHom (N.incl U)).comp (part φ V U)) := by
  have h : (part φ V U).domain ≤ φ.domain := fun _ h => (mem_domain_part.1 h).2.1
  refine ⟨(part φ V U).domain, h, fun x hx => LocalHom.mem_domain_comp.2 ⟨hx, trivial⟩, hA, ?_⟩
  have e₁ := LocalHom.comp_map_comp_inclusion (.ofHom (N.incl U)) (part φ V U)
    (fun x hx => LocalHom.mem_domain_comp.2 ⟨hx, trivial⟩) le_rfl fun _ => trivial
  have e₂ := incl_comp_lift ((part φ V U).map.comp (M.inclusion le_rfl)) (U := ⊤) fun _ => trivial
  have e₃ : (φ.map.comp (M.inclusion h)).comp (M.inclusion le_rfl) = φ.map.comp (M.inclusion h) :=
    congrArg φ.map.comp (inclusion_comp_inclusion le_rfl h)
  rw [← incl_comp_part φ V U] at e₃
  exact (e₁.trans ((congrArg (N.incl U).comp e₂).trans (e₃.trans (incl_comp_part φ V U)))).symm

theorem isIsometry_incl (Y : LineFamily S) (V : Opens Y.total.space) :
    LineFamily.IsIsometry (.id S) Y Y ⟨V, Y.total.incl V⟩ :=
  ⟨rfl, fun c' hc' c hc y hy hy' => (Y.isometricAt c' hc' c hc y.1 hy hy').pullback⟩

theorem isIsometry_part {Y Z : LineFamily S} {φ : LocalHom Y.total Z.total}
    (h : LineFamily.IsIsometry (.id S) Y Z φ) (V : Opens Y.total.space) (U : Opens Z.total.space) :
    LineFamily.IsIsometry (.id S) Y (Z.sub U) (part φ V U) :=
  (Z.isIsometry_toSub U).comp (h.comp (isIsometry_incl Y V))

section Near

variable {Y₀ Y₁ : LineObject S} (B : LineBordism Y₀ Y₁) {V₀ : Opens Y₀.total.space}
    {V₁ : Opens Y₁.total.space} (h₀ : range Y₀.incl ⊆ V₀) (h₁ : range Y₁.incl ⊆ V₁)

/-- The open set that consists of the core of `B` and points in the images of `V₀` and `V₁`. -/
def nearCore (V₀ : Opens Y₀.total.space) (V₁ : Opens Y₁.total.space) :
    Opens B.family.total.space :=
  ⟨interior (B.core ∪ B.source.image (V₀ ∩ Y₀.plus) ∪ B.target.image (V₁ ∩ Y₁.minus)),
    isOpen_interior⟩

theorem remainder_near : LineBordism.remainder (part B.source V₀ (nearCore B V₀ V₁))
    (part B.target V₁ (nearCore B V₀ V₁)) =
      B.family.total.incl (nearCore B V₀ V₁) ⁻¹' B.core := by
  rw [LineBordism.remainder, image_part, image_part]
  ext x
  constructor
  · intro hx
    rcases interior_subset x.2 with (h | h) | h
    · exact h
    · exact (hx (Or.inl h)).elim
    · exact (hx (Or.inr h)).elim
  · rintro hx (h | h)
    · exact hx (Or.inl (B.source.image_mono inter_subset_right h))
    · exact hx (Or.inr (B.target.image_mono inter_subset_right h))

/-- The bordism `B` near its core, with neighbourhoods of the cores of the two objects inside `V₀`
and `V₁`. -/
def near : LineBordism Y₀ Y₁ where
  family := B.family.sub (nearCore B V₀ V₁)
  source := part B.source V₀ (nearCore B V₀ V₁)
  target := part B.target V₁ (nearCore B V₀ V₁)
  isIsometry_source := isIsometry_part B.isIsometry_source _ _
  isIsometry_target := isIsometry_part B.isIsometry_target _ _
  core_subset_source y hy := mem_domain_part.2 ⟨h₀ hy, B.core_subset_source hy,
    B.isThickening V₀ V₁ h₀ h₁ (B.image_source_core_subset ⟨_, hy, rfl⟩)⟩
  core_subset_target y hy := mem_domain_part.2 ⟨h₁ hy, B.core_subset_target hy,
    B.isThickening V₀ V₁ h₀ h₁ (B.image_target_core_subset ⟨_, hy, rfl⟩)⟩
  injOn_source := injOn_part B.injOn_source
  injOn_target := injOn_part B.injOn_target
  disjoint_source := by
    have h := (B.disjoint_source.mono (B.source.image_mono (inter_subset_right (s := ↑V₀)))
      (B.target.image_mono (inter_subset_right (s := ↑V₁)))).preimage
        (B.family.total.incl (nearCore B V₀ V₁))
    rwa [← image_part, ← image_part] at h
  disjoint_target := by
    have h := (B.disjoint_target.mono (B.target.image_mono (inter_subset_right (s := ↑V₁)))
      (B.target.image_mono (inter_subset_right (s := ↑V₁)))).preimage
        (B.family.total.incl (nearCore B V₀ V₁))
    rwa [← image_part, ← image_part] at h
  isProperMap_core :=
    let e : (B.family.total.incl (nearCore B V₀ V₁) ⁻¹' B.core : Set (nearCore B V₀ V₁)) ≃ₜ
        B.core :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, B.isThickening V₀ V₁ h₀ h₁ x.2⟩, x.2⟩
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    (B.isProperMap_core.comp e.isProperMap).comp
      (Homeomorph.setCongr (remainder_near B)).isProperMap
  isThickening V V' h h' := by
    have k := (preimage_mono (B.isThickening (V₀ ⊓ V) (V₁ ⊓ V') (subset_inter h₀ h)
      (subset_inter h₁ h'))).trans (preimage_interior_subset_interior_preimage
        (B.family.total.incl (nearCore B V₀ V₁)).toContinuousMap.continuous)
    rw [preimage_union, preimage_union, Opens.coe_inf, Opens.coe_inf, inter_assoc, inter_assoc,
      ← image_part, ← image_part] at k
    exact (congrArg (fun s => s ⊆ interior (s ∪ _ ∪ _)) (remainder_near B)).mpr k

end Near

/-- The maps of the objects to `X` restrict to those of the bordism on smaller neighbourhoods. -/
theorem comp_part {Y : LineObject S} {M : Supermanifold.{0}} {φ : LocalHom Y.total M}
    {V : Opens Y.total.space} {u : MapToManifold I X Y.total} {v : MapToManifold I X M}
    (h : V ≤ φ.domain) (e : v.comp (φ.map.comp (Y.total.inclusion h)) = u.comp (Y.total.incl V))
    (U : Opens M.space) : (v.comp (M.incl U)).comp (part φ V U).map =
      u.comp (Y.total.incl (part φ V U).domain) := by
  have hV : (part φ V U).domain ≤ V := fun _ h => (mem_domain_part.1 h).1
  calc (v.comp (M.incl U)).comp (part φ V U).map
      = v.comp (φ.map.comp (Y.total.inclusion (hV.trans h))) :=
        (v.comp_comp _ _).trans (congrArg v.comp (incl_comp_part φ V U))
    _ = (v.comp (φ.map.comp (Y.total.inclusion h))).comp (Y.total.inclusion hV) :=
        (congrArg (fun k => v.comp (φ.map.comp k)) (inclusion_comp_inclusion hV h).symm).trans
          (v.comp_comp (φ.map.comp (Y.total.inclusion h)) (Y.total.inclusion hV)).symm
    _ = u.comp (Y.total.incl (part φ V U).domain) := by
        rw [e, MapToManifold.comp_comp, incl_comp_inclusion]

/-- Up to isomorphism the maps from the objects to a bordism over `X` respect the maps to `X`
wherever they are defined. -/
theorem exists_compatible (B : LineBordism.Over A₀ A₁) : ∃ B' : LineBordism.Over A₀ A₁,
    (∃ φ : Map (.id S) B' B, φ.onSource = .id _ ∧ φ.onTarget = .id _) ∧
      B'.toTarget.comp B'.source.map = A₀.2.comp (A₀.1.total.incl B'.source.domain) ∧
      B'.toTarget.comp B'.target.map = A₁.2.comp (A₁.1.total.incl B'.target.domain) := by
  obtain ⟨V₀, k₀, h₀, e₀⟩ := Germ.isOver_mk_iff.1 B.isOver_incoming
  obtain ⟨V₁, k₁, h₁, e₁⟩ := Germ.isOver_mk_iff.1 B.isOver_outgoing
  have c₀ := comp_part k₀ e₀ (nearCore B.toLineBordism V₀ V₁)
  have c₁ := comp_part k₁ e₁ (nearCore B.toLineBordism V₀ V₁)
  let B' : LineBordism.Over A₀ A₁ := ⟨near B.toLineBordism h₀ h₁,
    B.toTarget.comp (B.family.total.incl _), ⟨_, rfl, c₀⟩, ⟨_, rfl, c₁⟩⟩
  have hc : B'.core = B.family.total.incl _ ⁻¹' B.core := remainder_near B.toLineBordism
  let f : Germ B'.core B.core := Quot.mk _ ⟨.ofHom (B.family.total.incl _), fun _ _ => trivial, by
    rintro _ ⟨x, hx, rfl⟩
    exact hc.subset hx⟩
  refine ⟨B', ⟨⟨⟨f, ⟨_, rfl, (B.family.subIncl _).isIsometry⟩, .id _, .id _, ?_, ?_⟩, ?_, ?_⟩,
    rfl, rfl⟩, c₀, c₁⟩
  · exact (Germ.comp_id _).trans (Quot.sound (agreeNear_part B'.core_subset_source))
  · exact (Germ.comp_id _).trans (Quot.sound (agreeNear_part B'.core_subset_target))
  · refine ⟨Germ.isFibrewise_id _ _, Germ.isFibrewise_id _ _, fun s => ⟨fun _ hx => hx,
      fun x _ y _ e => Subtype.ext (Subtype.ext (congrArg (fun z : B.core => z.1) e)),
      fun y hy => ⟨⟨⟨y.1, B.isThickening V₀ V₁ h₀ h₁ y.2⟩, hc.superset y.2⟩, hy, rfl⟩⟩⟩
  · exact ⟨_, rfl, (B.toTarget.comp_comp (B.family.total.incl _) _).symm⟩

end Over

end LineTwistSanity

end Supermanifold

end
