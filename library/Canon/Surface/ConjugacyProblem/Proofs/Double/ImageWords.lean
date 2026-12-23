/-
The words of the program give the action of an encoded homeomorphism on the double.
-/
import Canon.Lemmas.FundamentalGroup.HomeomorphAut
import Canon.Surface.ConjugacyProblem.Proofs.Double.Marking

/-!
# The words of an encoded homeomorphism

An encoded homeomorphism sends the steps of a side to walks on the same side.  So a homeomorphism
of the double that acts on both copies as the encoded one sends the loop of a closed walk to the
loop of the image walk, and in a marking given by a certificate its automorphism has the words of
the program as values.

* `imageVertex`, `walkEnd_flatMap_imageSteps`: the image walks.
* `edgeVal_comap`: the image of a step.
* `exists_mulAut_doubleState`: the words of the program are the automorphism of the double.
* `isConj_cycleSteps`: the cycle words are the classes of the rim polygons.

This file contains lemmas and auxiliary definitions only.
-/

open AbstractSimplicialComplex Manifold3 PLEncoding Canon Set
open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)

namespace NormalSurfaces.Conjugacy

variable {c : ℕ × List (List ℕ)}

/-! ### Walks given by labels -/

theorem map_range_steps_cons (k : Bool) (a b : ℕ) (r : List ℕ) :
    ((List.range ((a :: b :: r).length - 1)).map fun i =>
        ((k, (a :: b :: r).getD i 0, (a :: b :: r).getD (i + 1) 0) : EdgeStep)) =
      (k, a, b) :: (List.range ((b :: r).length - 1)).map fun i =>
        (k, (b :: r).getD i 0, (b :: r).getD (i + 1) 0) := by
  simp [List.range_succ_eq_map, Function.comp_def]

/-- Walks compose. -/
theorem walkEnd_append {u v : SideLabel} {l : List EdgeStep} (h : walkEnd c u l = some v)
    (l' : List EdgeStep) : walkEnd c u (l ++ l') = walkEnd c v l' := by
  rw [walkEnd, List.foldl_append, show l.foldl (stepFrom c) (some u) = some v from h, walkEnd]

/-- Labels that follow each other in simplices give a walk on each side. -/
theorem walkEnd_map_range (k : Bool) : ∀ w : List ℕ, ∀ hne : w ≠ [],
    w.IsChain (fun a b => inCommonFace c a b = true) →
      walkEnd c (labelVertex c k (w.headD 0)) ((List.range (w.length - 1)).map fun i =>
          (k, w.getD i 0, w.getD (i + 1) 0)) = some (labelVertex c k (w.getLast hne))
  | [a], _, _ => by simp [walkEnd]
  | a :: b :: r, _, h => by
    obtain ⟨hab, h⟩ := List.isChain_cons_cons.1 h
    rw [map_range_steps_cons, List.getLast_cons_cons,
      ← walkEnd_map_range k (b :: r) (List.cons_ne_nil _ _) h, walkEnd, List.foldl_cons]
    simp [stepFrom, hab, walkEnd]

theorem walkVal_eq_prod {H : Type*} [Group H] (σ : ℕ → ℕ → H) (k : Bool) : ∀ w : List ℕ,
    walkVal σ w = (((List.range (w.length - 1)).map fun i =>
      ((k, w.getD i 0, w.getD (i + 1) 0) : EdgeStep)).map fun g => σ g.2.1 g.2.2).prod
  | [] => by simp [walkVal]
  | [_] => by simp [walkVal]
  | a :: b :: r => by
    rw [map_range_steps_cons, List.map_cons, List.prod_cons, walkVal,
      walkVal_eq_prod σ k (b :: r)]

variable {e : List (List ℕ) × List (List ℕ) × List (List ℕ)}
  {f : tetrahedraSpace c ≃ₜ tetrahedraSpace c}

/-- The vertex at which the walks of the images of a vertex meet. -/
def imageVertex (c : ℕ × List (List ℕ)) (e : List (List ℕ) × List (List ℕ) × List (List ℕ))
    (u : SideLabel) : SideLabel :=
  labelVertex c u.1 (imageLabel e u.2)

/-- Labels of a point of a shared face are shared. -/
theorem isShared_of_apply_ne_zero {x : Fin (c.1 + 1) → ℝ}
    (hx : x ∈ faceSpace (sharedFamily c)) {i : Fin (c.1 + 1)} (hi : x i ≠ 0) :
    isShared c i i = true := by
  obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx
  have := mem_of_mem_closedFace_of_ne_zero hxs hi
  exact isShared_of_mem hs this this

/-- The corners and their images lie in a simplex with the label of the image. -/
theorem exists_face_imageLabel (h : IsEncodingOf c e f) {a : ℕ}
    (ha : inCommonFace c a a = true) (x : tetrahedraSpace c)
    (hx : (x : Fin (c.1 + 1) → ℝ) = labelPoint c.1 a) :
    ∃ i : Fin (c.1 + 1), (i : ℕ) = imageLabel e a ∧ (f x : Fin (c.1 + 1) → ℝ) i ≠ 0 ∧
      ∃ m ∈ c.2, (i : ℕ) ∈ m ∧ (f x : Fin (c.1 + 1) → ℝ) ∈ faceSet c.1 m := by
  obtain ⟨hle, -, m, hm, ham, -⟩ := inCommonFace_iff.1 ha
  obtain ⟨j, hj, hpj⟩ := edgeNumbers_self h hm ham hle
  obtain ⟨-, ⟨l, hl, hjl⟩, -⟩ := mem_edgeCandidates.1
    (mem_edgeNumbers.1 (show j ∈ edgeNumbers e.1 e.2.2 a a by simp [hj]))
  have hfx : (f x : Fin (c.1 + 1) → ℝ) = point c.1 e.2.1 j := by
    simpa using apply_segment h hl hjl hjl le_rfl zero_le_one x (by simp [hx, hpj])
  have ht := target_subdivision h
  obtain ⟨hlab, hspec⟩ := supportLabel_spec ht (lt_length_of_mem ht hl hjl)
  have hL : supportLabel (e.2.1.getD j []) = imageLabel e a := by simp [imageLabel, edgeWalk, hj]
  obtain ⟨m', hm', hsup⟩ := exists_support_face ht hl hjl
  refine ⟨⟨imageLabel e a, Nat.lt_succ_of_le (hL ▸ hlab)⟩, rfl, fun h0 => ?_, m', hm',
    show imageLabel e a ∈ m' from hL ▸ hspec m' (hsup j hjl).2,
    by rw [hfx]; exact mem_faceSet.2 (hsup j hjl)⟩
  refine absurd (hspec ((List.range (c.1 + 1)).filter fun i => decide (i ≠ imageLabel e a))
    fun i hi => ?_) fun hmem => of_decide_eq_true (List.mem_filter.1 hmem).2 hL
  rw [List.mem_filter, List.mem_range] at hi
  obtain rfl : i = ⟨imageLabel e a, Nat.lt_succ_of_le (hL ▸ hlab)⟩ :=
    Fin.ext (by simpa [i.2] using hi)
  rw [← hfx]
  exact h0

variable {F : ListedDouble c ≃ₜ ListedDouble c}

/-- A map that acts on both copies keeps the shared labels shared. -/
theorem labelVertex_imageLabel (h : IsEncodingOf c e f)
    (hF : ∀ k x, F (sideEmb c k x) = sideEmb c k (f x)) (k : Bool) {a : ℕ}
    (ha : inCommonFace c a a = true) :
    imageVertex c e (labelVertex c k a) = labelVertex c k (imageLabel e a) := by
  cases hs : isShared c a a
  · simp [imageVertex, labelVertex, hs]
  have hx := labelPoint_mem_space ha
  obtain ⟨i, hi, hne, -⟩ := exists_face_imageLabel h ha ⟨_, hx⟩ rfl
  obtain ⟨hle, -⟩ := inCommonFace_iff.1 ha
  have hmem : (f ⟨_, hx⟩ : Fin (c.1 + 1) → ℝ) ∈ faceSpace (sharedFamily c) := by
    have hxy : sideEmb c false ⟨_, hx⟩ = sideEmb c true ⟨_, hx⟩ := sideEmb_eq_iff.2
      ⟨rfl, .inr (mem_iUnion₂.2 ⟨_, mem_sharedFamily_of_isShared hle hle ha hs,
        labelPoint_mem_closedFace (i := ⟨a, Nat.lt_succ_of_le hle⟩) (by simp)⟩)⟩
    have := congrArg F hxy
    rw [hF, hF, sideEmb_eq_iff] at this
    exact this.2.resolve_left (by simp)
  have hs' : isShared c (imageLabel e a) (imageLabel e a) = true :=
    hi ▸ isShared_of_apply_ne_zero hmem hne
  simp [imageVertex, labelVertex, hs, hs']

/-- The walk of an edge consists of edges. -/
theorem isChain_inCommonFace (h : IsEncodingOf c e f) {a b : ℕ}
    (hg : inCommonFace c a b = true) :
    (edgeWalk e a b).IsChain fun a b => inCommonFace c a b = true := by
  obtain ⟨ha, hb, m, hm, ham, hbm⟩ := inCommonFace_iff.1 hg
  obtain ⟨hchain, hle⟩ := isChain_edgeWalk h hm ham hbm hb
  rw [List.isChain_iff_getElem] at hchain ⊢
  intro r hr
  obtain ⟨m', hm', h1, h2⟩ := hchain r hr
  exact inCommonFace_iff.2 ⟨hle _ (List.getElem_mem _), hle _ (List.getElem_mem _), m', hm', h1, h2⟩

/-- The image of a step is a walk between the images of its ends. -/
theorem walkEnd_imageSteps (h : IsEncodingOf c e f)
    (hF : ∀ k x, F (sideEmb c k x) = sideEmb c k (f x)) {g : EdgeStep}
    (hg : inCommonFace c g.2.1 g.2.2 = true) :
    walkEnd c (imageVertex c e (labelVertex c g.1 g.2.1)) (imageSteps e g) =
      some (imageVertex c e (labelVertex c g.1 g.2.2)) := by
  obtain ⟨hA, hB⟩ := inCommonFace_self hg
  obtain ⟨ha, hb, m, hm, ham, hbm⟩ := inCommonFace_iff.1 hg
  obtain ⟨hhead, hlast⟩ := edgeWalk_ends h hm ham hbm ha hb
  have hne : edgeWalk e g.2.1 g.2.2 ≠ [] := edgeWalk_ne_nil h hm ham ha
  rw [labelVertex_imageLabel h hF _ hA, labelVertex_imageLabel h hF _ hB, ← hhead, ← hlast,
    List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, Option.getD_some]
  exact walkEnd_map_range g.1 _ hne (isChain_inCommonFace h hg)

/-- The image of a walk is a walk between the images of its ends. -/
theorem walkEnd_flatMap_imageSteps (h : IsEncodingOf c e f)
    (hF : ∀ k x, F (sideEmb c k x) = sideEmb c k (f x)) :
    ∀ {l : List EdgeStep} {u v : SideLabel}, walkEnd c u l = some v →
      walkEnd c (imageVertex c e u) (l.flatMap (imageSteps e)) = some (imageVertex c e v)
  | [], _, _, hl => by obtain ⟨⟩ := hl; rfl
  | g :: t, u, v, hl => by
    have hg := inCommonFace_of_walk hl g List.mem_cons_self
    simp only [walkEnd, List.foldl_cons, stepFrom, Option.bind_some] at hl
    by_cases hu : labelVertex c g.1 g.2.1 = u
    · subst hu
      simp only [hg, decide_true, Bool.and_self, cond_true] at hl
      rw [List.flatMap_cons, walkEnd_append (walkEnd_imageSteps h hF hg)]
      exact walkEnd_flatMap_imageSteps h hF hl
    · simp [hu, foldl_stepFrom_none] at hl

/-- The segment from the image of a corner to the label of its walks. -/
noncomputable def imageGauge {H : Type*} [Group H] (τ : PathTransport (ListedDouble c) H)
    (e : List (List ℕ) × List (List ℕ) × List (List ℕ))
    (f : tetrahedraSpace c ≃ₜ tetrahedraSpace c) (u : SideLabel) : H :=
  open Classical in
  if h : labelPoint c.1 u.2 ∈ tetrahedraSpace c then
    segVal (τ.comap (sideEmb c u.1)) (f ⟨_, h⟩ : Fin (c.1 + 1) → ℝ)
      (labelPoint c.1 (imageLabel e u.2))
  else 1

theorem imageGauge_labelVertex {H : Type*} [Group H] (τ : PathTransport (ListedDouble c) H)
    (h : IsEncodingOf c e f) (hF : ∀ k x, F (sideEmb c k x) = sideEmb c k (f x)) (k : Bool)
    {a : ℕ} (ha : inCommonFace c a a = true) :
    imageGauge τ e f (labelVertex c k a) = segVal (τ.comap (sideEmb c k))
      (f ⟨_, labelPoint_mem_space ha⟩ : Fin (c.1 + 1) → ℝ) (labelPoint c.1 (imageLabel e a)) := by
  rw [imageGauge, dif_pos (show labelPoint c.1 (labelVertex c k a).2 ∈ _ from
    labelPoint_mem_space ha)]
  cases hs : isShared c a a
  · simp [labelVertex, hs]
  cases k
  · rfl
  have hx := labelPoint_mem_space ha
  obtain ⟨i, hi, hne, -⟩ := exists_face_imageLabel h ha ⟨_, hx⟩ rfl
  obtain ⟨hle, -⟩ := inCommonFace_iff.1 ha
  have hxy : sideEmb c false ⟨_, hx⟩ = sideEmb c true ⟨_, hx⟩ := sideEmb_eq_iff.2
    ⟨rfl, .inr (mem_iUnion₂.2 ⟨_, mem_sharedFamily_of_isShared hle hle ha hs,
      labelPoint_mem_closedFace (i := ⟨a, Nat.lt_succ_of_le hle⟩) (by simp)⟩)⟩
  have := congrArg F hxy
  rw [hF, hF, sideEmb_eq_iff] at this
  obtain ⟨s, hs', hfs⟩ := mem_iUnion₂.1 (this.2.resolve_left (by simp))
  simp only [labelVertex, hs, Bool.not_true, Bool.and_false]
  exact segVal_side_shared τ hs' hfs
    (hi ▸ labelPoint_mem_closedFace (mem_of_mem_closedFace_of_ne_zero hfs hne)) false true

/-- The image of a step has, up to the gauge, the value of its walk. -/
theorem edgeVal_comap {H : Type*} [Group H] (τ : PathTransport (ListedDouble c) H)
    (h : IsEncodingOf c e f) (hF : ∀ k x, F (sideEmb c k x) = sideEmb c k (f x)) {g : EdgeStep}
    (hg : inCommonFace c g.2.1 g.2.2 = true) :
    edgeVal (τ.comap (F : C(ListedDouble c, ListedDouble c))) g =
      imageGauge τ e f (labelVertex c g.1 g.2.1) * ((imageSteps e g).map (edgeVal τ)).prod *
        (imageGauge τ e f (labelVertex c g.1 g.2.2))⁻¹ := by
  obtain ⟨k, a, b⟩ := g
  obtain ⟨hA, hB⟩ := inCommonFace_self hg
  obtain ⟨ha, hb, m, hm, ham, hbm⟩ := inCommonFace_iff.1 hg
  rw [imageGauge_labelVertex τ h hF k hA, imageGauge_labelVertex τ h hF k hB]
  set hol := τ.comap (sideEmb c k)
  have hwalk : walkVal (fun a b => segVal hol (labelPoint c.1 a) (labelPoint c.1 b))
      (edgeWalk e a b) = ((imageSteps e (k, a, b)).map (edgeVal τ)).prod := by
    rw [walkVal_eq_prod _ k]
    refine congrArg List.prod (List.map_congr_left fun g hg' => ?_)
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hg'
    rfl
  have hcomap : (τ.comap (F : C(ListedDouble c, ListedDouble c))).comap (sideEmb c k) =
      hol.comap (f : C(tetrahedraSpace c, tetrahedraSpace c)) :=
    PathTransport.ext' fun γ => toFun_congr τ fun t => hF k (γ t)
  rw [edgeVal, hcomap]
  rcases eq_or_ne a b with rfl | hab
  · have hw := edgeWalk_self h hm ham ha
    have hX := faceSet_subset hm (List.Subset.refl m)
    rw [segVal_self (convex_faceSet c.1 m) hX (labelPoint_mem ha ham), ← hwalk, hw]
    simp [walkVal]
  · obtain ⟨i, hi, -, m', hm', him, hfm⟩ :=
      exists_face_imageLabel h hB ⟨_, labelPoint_mem_space hB⟩ rfl
    obtain ⟨hhead, hlast⟩ := edgeWalk_ends h hm ham hbm ha hb
    rw [segVal_map_edge h hm ham hbm ha hb hab
      (x := ⟨_, labelPoint_mem_space hA⟩) (y := ⟨_, labelPoint_mem_space hB⟩) rfl rfl,
      hhead, hlast, hwalk]
    refine congrArg (HMul.hMul _) (eq_inv_of_mul_eq_one_left ?_)
    exact segVal_mul_symm (convex_faceSet c.1 m') (faceSet_subset hm' (List.Subset.refl m'))
      (hi ▸ labelPoint_mem (Nat.lt_succ_iff.1 i.2) him) hfm

section Values

variable [PathConnectedSpace (ListedDouble c)] {A : ℕ → GenWord → Bool} {z : DoubleCert}

/-- **The words of the program give the automorphism of the double.** -/
theorem exists_mulAut_doubleState (hA : IsWordTest A) (hz : checksMarking A c z = true)
    (μ : SurfaceGroup z.1.1 ≃* FundamentalGroup.Concat (ListedDouble c) (basePoint c))
    (hμ : ∀ (l : List EdgeStep) (u : SideLabel), walkEnd c u l = some u →
      μ (surfaceVal z.1.1 (stepsImage c z l)) =
        walkClass c (treeWalk z u) * walkClass c l * (walkClass c (treeWalk z u))⁻¹)
    (h : IsEncodingOf c e f) (hF : ∀ k x, F (sideEmb c k x) = sideEmb c k (f x)) :
    ∃ γ : Path (F (basePoint c)) (basePoint c), Represents ((doubleState c z e).1.getD 0 [])
      ((μ.trans (F.mulAutFundamentalGroup γ)).trans μ.symm).toMonoidHom := by
  classical
  simp only [checksMarking, checksWalks, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.mem_range, sameVal_iff hA] at hz
  obtain ⟨⟨⟨⟨⟨⟨⟨hbase, -⟩, hlen⟩, hgens⟩, -⟩, hmark⟩, -⟩, -⟩ := hz
  have hone : walkClass c (treeWalk z (baseVertex c)) = 1 := by simp [walkClass, hbase]
  set u' := imageVertex c e (baseVertex c)
  set T := walkClass c (treeWalk z u')
  set σ := baseTransport c
  set q := imageGauge σ e f (baseVertex c)
  obtain ⟨δ, hδ⟩ := Path.Homotopic.Quotient.mk_surjective (q * T⁻¹).unop
  have hδ' : FundamentalGroup.Concat.mk δ = q * T⁻¹ := MulOpposite.unop_injective hδ
  let γ := (pathFromBase (F (basePoint c))).symm.trans δ
  have hγ : σ.toFun γ = q * T⁻¹ := by
    rw [PathTransport.map_trans, PathTransport.toFun_symm, baseTransport_pathFromBase, inv_one,
      one_mul, baseTransport_loop, hδ']
  refine ⟨γ, fun x => ?_⟩
  set k := letterIndex x
  have hk : k < 2 * z.1.1 := letterIndex_lt x
  set l := z.1.2.1.getD k []
  have hl : walkEnd c (baseVertex c) l = some (baseVertex c) := by
    have hk' : k < z.1.2.1.length := hlen ▸ hk
    rw [show l = z.1.2.1[k] by simp [l, List.getD_eq_getElem?_getD, hk']]
    exact hgens _ (List.getElem_mem hk')
  have hx : μ (PresentedGroup.of x) = walkClass c l := by
    have := hμ l _ hl
    rw [hone, one_mul, inv_one, mul_one, hmark k hk, genLetter, surfaceVal_single] at this
    exact this
  obtain ⟨α, hα⟩ := Path.Homotopic.Quotient.mk_surjective (walkClass c l).unop
  have hα' : FundamentalGroup.Concat.mk α = walkClass c l := MulOpposite.unop_injective hα
  have hFα : σ.toFun (α.map F.continuous) =
      q * walkClass c (l.flatMap (imageSteps e)) * q⁻¹ := by
    have h1 : (σ.comap (F : C(ListedDouble c, ListedDouble c))).toFun α =
        σ.toFun (α.map F.continuous) := rfl
    rw [← h1, toFun_eq_prod_edgeVal _ hl hα'.symm,
      List.map_congr_left fun g hg => edgeVal_comap σ h hF (inCommonFace_of_walk hl g hg),
      prod_gauge_walk (fun g => ((imageSteps e g).map (edgeVal σ)).prod) (imageGauge σ e f)
        l _ _ hl]
    refine congrArg (q * · * q⁻¹) ?_
    have hall := inCommonFace_of_walk (walkEnd_flatMap_imageSteps h hF hl)
    rw [walkClass, map_list_prod, List.map_map]
    refine Eq.trans ?_ (congrArg List.prod (List.map_congr_left fun g hg =>
      (edgeLift_stepVal σ (hall g hg)).symm))
    rw [List.map_flatMap, List.flatMap_def, List.prod_flatten, List.map_map]
    rfl
  refine μ.injective ?_
  show μ (μ.symm (F.mulAutFundamentalGroup γ (μ (PresentedGroup.of x)))) = _
  rw [MulEquiv.apply_symm_apply, hx, ← hα', Homeomorph.mulAutFundamentalGroup_concatMk,
    ← baseTransport_loop, PathTransport.map_trans, PathTransport.map_trans,
    PathTransport.toFun_symm, hγ, hFα, mul_inv_rev, inv_inv]
  have hw : ((doubleState c z e).1.getD 0 []).getD (letterIndex x) [] =
      stepsImage c z (l.flatMap (imageSteps e)) := by
    have hk' : k < z.1.2.1.length := hlen ▸ hk
    simp [doubleState, l, k, List.getD_eq_getElem?_getD, hk']
  rw [hw, hμ _ _ (walkEnd_flatMap_imageSteps h hF hl)]
  simp only [T, u']
  group

/-- **The cycle words are the classes of the rim polygons.** -/
theorem isConj_cycleSteps (hc : checksCycles c z = true)
    (μ : SurfaceGroup z.1.1 ≃* FundamentalGroup.Concat (ListedDouble c) (basePoint c))
    (hμ : ∀ (l : List EdgeStep) (u : SideLabel), walkEnd c u l = some u →
      μ (surfaceVal z.1.1 (stepsImage c z l)) =
        walkClass c (treeWalk z u) * walkClass c l * (walkClass c (treeWalk z u))⁻¹)
    {l : List ℕ} (hl : l ∈ z.2.2.1) :
    IsConj (walkClass c (cycleSteps l)) (μ (surfaceVal z.1.1 (stepsImage c z (cycleSteps l)))) := by
  simp only [checksCycles, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.mem_range] at hc
  obtain ⟨h3, hrim⟩ := hc.1.1 l hl
  have hclosed : walkEnd c (labelVertex c false (l.getD 0 0)) (cycleSteps l) =
      some (labelVertex c false (l.getD 0 0)) := by
    have hne : l ++ [l.getD 0 0] ≠ [] := by simp
    have hsteps : cycleSteps l = (List.range ((l ++ [l.getD 0 0]).length - 1)).map fun i =>
        (false, (l ++ [l.getD 0 0]).getD i 0, (l ++ [l.getD 0 0]).getD (i + 1) 0) := by
      simp only [cycleSteps, List.length_append, List.length_cons, List.length_nil,
        Nat.zero_add, Nat.add_sub_cancel]
      refine List.map_congr_left fun i hi => ?_
      rw [List.mem_range] at hi
      rcases eq_or_ne (i + 1) l.length with hi' | hi'
      · simp [cycleNext, hi', List.getD_eq_getElem?_getD, List.getElem?_append, hi]
      · have : i + 1 < l.length := by omega
        simp [cycleNext, hi', List.getD_eq_getElem?_getD, List.getElem?_append, hi, this]
    rw [hsteps]
    refine (congrArg (walkEnd c · _) ?_).trans ((walkEnd_map_range false _ hne ?_).trans ?_)
    · obtain _ | ⟨a, r⟩ := l
      · simp at h3
      · simp
    · rw [List.isChain_iff_getElem]
      intro i hi
      have hi' : i < l.length := by simpa using hi
      have hr := hrim i hi'
      simp only [isRimPair, Bool.and_eq_true, List.any_eq_true, isTriangleAt, hasLabel,
        decide_eq_true_eq, exists_eq_right, mem_faceLabels] at hr
      obtain ⟨⟨-, m, hm, ⟨-, ha, ham⟩, hb, hbm⟩, -⟩ := hr
      refine inCommonFace_iff.2 ?_
      have h1 : (l ++ [l.getD 0 0])[i] = l.getD i 0 := by
        simp [hi', List.getD_eq_getElem?_getD]
      have h2 : (l ++ [l.getD 0 0])[i + 1] = cycleNext l i := by
        rcases eq_or_ne (i + 1) l.length with hi'' | hi''
        · simp [cycleNext, hi'']
        · have : i + 1 < l.length := by omega
          simp [cycleNext, hi'', this, List.getD_eq_getElem?_getD]
      rw [h1, h2]
      exact ⟨ha, hb, m, hm, ham, hbm⟩
    · simp
  exact isConj_iff.2 ⟨_, (hμ _ _ hclosed).symm⟩

end Values

end NormalSurfaces.Conjugacy
