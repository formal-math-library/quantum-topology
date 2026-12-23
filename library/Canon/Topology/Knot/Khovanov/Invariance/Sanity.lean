import Canon.Topology.Knot.Khovanov.Invariance

noncomputable section

open CategoryTheory Limits Khovanov
open scoped TensorProduct

universe u v

namespace Khovanov.InvarianceSanity

/-- The constant cube on one crossing with vertex `A` and identity edges. -/
abbrev constCube : CommCube (Fin 1) GradedModule.{0} := (Functor.const _).obj frobeniusModule

/-- The splitting `V' = 0`, `V'' = V` of `constCube`. -/
def trivialSplitting : constCube.Splitting where
  fst _ := ⊥
  snd _ := ⊤
  isCompl _ := isCompl_bot_top
  fst_graded _ := by simp
  snd_graded L := by
    simp only [Submodule.restrictScalars_top, top_inf_eq]
    exact (constCube.obj L).isInternal.submodule_iSup_eq_top.symm
  map_fst _ _ := bot_le
  map_snd _ _ := le_top

/-- `constCube` has a left-curl splitting at its crossing. -/
def trivialLeftCurl : constCube.LeftCurlSplitting 0 where
  toSplitting := trivialSplitting
  fst_eq_ker _ _ := LinearMap.ker_id.symm
  fst_eq_bot _ _ := rfl

/-- `constCube` has a right-curl splitting at its crossing. -/
def trivialRightCurl : constCube.RightCurlSplitting 0 where
  toSplitting := trivialSplitting
  fst_eq_bot _ _ := rfl
  snd_eq_range _ _ := LinearMap.range_id.symm

section Curl

variable {I : Type} [DecidableEq I] {V : CommCube I GradedModule.{0}} {a : I}

/-- A splitting is a direct sum at every vertex, `V'(L) + V''(L) = V(L)`: fails for a splitting
asking only `V' ∩ V'' = 0` (a summand that does not span).
Catalogue: qt-con-splitting-of-the-i-cube-v-d1-as-v-v-left-twisted-curl. -/
theorem splitting_sup_eq_top (S : V.Splitting) (L : Finset I) : S.fst L ⊔ S.snd L = ⊤ :=
  (S.isCompl L).sup_eq_top

/-- Left curl: `V''(L) = V_D1(L)` on the face `∗1`: fails if `V'` is not `0` on `∗1` or the two
summands are not complementary.
Catalogue: qt-con-splitting-of-the-i-cube-v-d1-as-v-v-left-twisted-curl. -/
theorem leftCurl_snd_eq_top (S : V.LeftCurlSplitting a) (L : Finset I) (h : a ∈ L) :
    S.snd L = ⊤ := by
  have := S.isCompl L
  rw [S.fst_eq_bot L h] at this
  exact eq_top_of_bot_isCompl this

/-- Left curl: `ξ_a` is injective on `V''(L)` on the face `∗0` (`ι_a ≅ ξ_a ι_a`, Prop. 11): fails
if `V'(∗0)` is not the kernel of `ξ_a`.
Catalogue: qt-con-splitting-of-the-i-cube-v-d1-as-v-v-left-twisted-curl. -/
theorem leftCurl_disjoint_ker (S : V.LeftCurlSplitting a) (L : Finset I) (h : a ∉ L) :
    Disjoint (S.snd L) (LinearMap.ker (V.structureMap L a).toLinearMap) := by
  have := S.isCompl L
  rw [S.fst_eq_ker L h] at this
  exact this.symm.disjoint

/-- Right curl: `V''(L) = V_D1(L)` on the face `∗0`: fails if `V'` is not `0` on `∗0`.
Catalogue: qt-con-splitting-of-the-i-cube-v-d1-as-v-v-right-twisted-curl. -/
theorem rightCurl_snd_eq_top (S : V.RightCurlSplitting a) (L : Finset I) (h : a ∉ L) :
    S.snd L = ⊤ := by
  have := S.isCompl L
  rw [S.fst_eq_bot L h] at this
  exact eq_top_of_bot_isCompl this

/-- Right curl: `V'(La)` meets the image `Δ_a` of `ξ_a` trivially: fails if `V''(∗1)` is not the
image of `ξ_a`.
Catalogue: qt-con-splitting-of-the-i-cube-v-d1-as-v-v-right-twisted-curl. -/
theorem rightCurl_disjoint_range (S : V.RightCurlSplitting a) (L : Finset I) (h : a ∉ L) :
    Disjoint (S.fst (insert a L)) (LinearMap.range (V.structureMap L a).toLinearMap) := by
  have := S.isCompl (insert a L)
  rw [S.snd_eq_range L h] at this
  exact this.disjoint

end Curl

/-- On the constant cube (edges the identity, so `ker ξ_a = 0`) every left-curl splitting has
`V' = 0`: fails if `V'(∗0)` is all of `V(∗0)` rather than `ker ξ_a`.
Catalogue: qt-con-splitting-of-the-i-cube-v-d1-as-v-v-left-twisted-curl. -/
theorem constCube_leftCurl_fst (S : constCube.LeftCurlSplitting 0) (L : Finset (Fin 1)) :
    S.fst L = ⊥ := by
  by_cases h : (0 : Fin 1) ∈ L
  · exact S.fst_eq_bot L h
  · exact (S.fst_eq_ker L h).trans LinearMap.ker_id

/-- Both curl splittings exist on the constant cube (`V' = 0`, `V'' = V`): fails if `V''(∗1)` is
required to be `0` instead of the image of `ξ_a`, or `V'(∗0)` to be everything.
Catalogue: qt-con-splitting-of-the-i-cube-v-d1-as-v-v-right-twisted-curl. -/
theorem constCube_curl_nonempty :
    Nonempty (constCube.LeftCurlSplitting 0) ∧ Nonempty (constCube.RightCurlSplitting 0) :=
  ⟨⟨trivialLeftCurl⟩, ⟨trivialRightCurl⟩⟩

section VertexSpan

variable {I : Type} [DecidableEq I] [Fintype I] {R : Type u} [CommRing R]
  (W : SkewCube I (ModuleCat.{v} R))

/-- The span of the zero family of vertex submodules is `0`: fails if `vertexSpan` ignores the
family (takes the whole summands `V(L)`).
Catalogue: qt-con-splitting-of-the-i-cube-v-d1-as-v-v-left-twisted-curl. -/
theorem vertexSpan_bot (n : ℤ) : W.vertexSpan (fun _ => ⊥) n = ⊥ := by
  simp [SkewCube.vertexSpan]

/-- The span of the full family is all of `C^n`: fails if `vertexSpan` misses vertices of
`C^n` (e.g. an index other than `|L| = n`).
Catalogue: qt-con-splitting-of-the-i-cube-v-d1-as-v-v-left-twisted-curl. -/
theorem vertexSpan_top (n : ℤ) : W.vertexSpan (fun _ => ⊤) n = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  have hx := congrArg (fun g => g.hom x) (biproduct.total
    (f := fun L : {L : Finset I // (L.card : ℤ) = n} => W.obj L.1))
  simp only [ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_id, LinearMap.id_apply] at hx
  rw [← hx]
  exact sum_mem fun L _ =>
    Submodule.mem_iSup_of_mem L (Submodule.mem_map_of_mem Submodule.mem_top)

end VertexSpan

/-- For the splitting `V' = 0` of the constant cube, `C(V' ⊗ E) = 0` in every degree, for every
sign assignment: fails if `fstComplex` is built from `V''` or ignores `V'`.
Catalogue: qt-con-splitting-of-the-i-cube-v-d1-as-v-v-left-twisted-curl. -/
theorem trivialSplitting_fstComplex (s : Finset (Fin 1) → Fin 1 → ℤ) (hs) (n : ℤ) :
    trivialSplitting.fstComplex s hs n = ⊥ :=
  vertexSpan_bot _ n

/-- For the splitting `V'' = V` of the constant cube, `C(V'' ⊗ E)` is all of `C(V ⊗ E)`: fails if
`sndComplex` is built from `V'`.
Catalogue: qt-con-splitting-of-the-i-cube-v-d1-as-v-v-right-twisted-curl. -/
theorem trivialSplitting_sndComplex (s : Finset (Fin 1) → Fin 1 → ℤ) (hs) (n : ℤ) :
    trivialSplitting.sndComplex s hs n = ⊤ :=
  vertexSpan_top _ n

/-- The face `∗10` at `a = 0`, `b = 1` sends `∅` to `{0}`: fails for a face functor with `u` and
`v` exchanged.
Catalogue: qt-con-the-commutative-square-of-cube-maps-1-4-and-induced-complex. -/
theorem squareFace_one_zero :
    (CommCube.squareFace (0 : Fin 2) 1 true false).obj ∅ = {0} := by decide

section Face

variable {I : Type} [DecidableEq I] {B : Type*} [Category B] [Preadditive B] (W : SkewCube I B)
  {a b : I}

/-- The face `∗00` keeps the edges `ξ_c` of `W` (sign `(−1)^0`): fails for a face with a global
sign flip, or the sign `(−1)^{u+v+1}`.
Catalogue: qt-con-decomposition-of-c-d1-as-a-z-z-graded-r-module-with-the-diff. -/
theorem face_zero_zero_map (L : Finset {x // x ≠ a ∧ x ≠ b}) (c : {x // x ≠ a ∧ x ≠ b})
    (hc : c ∉ L) : (W.face a b false false).map L c hc =
      W.map _ c.1 ((SkewCube.mem_squareFace_obj (u := false) (v := false) L c).not.2 hc) ≫
        eqToHom (congrArg W.obj
          (SkewCube.insert_squareFace_obj (u := false) (v := false) L c)) := by
  show ((-1 : ℤ) ^ (false.toNat + false.toNat)) • _ = _
  rw [show ((-1 : ℤ) ^ (false.toNat + false.toNat)) = 1 by rfl]
  exact one_smul ℤ _

/-- The face `∗01` has the edges `−ξ_c` (`C(D1(∗01))[−1]`, Khovanov's `−d₀₁`): fails if the sign
`(−1)^{u+v}` is dropped.
Catalogue: qt-con-decomposition-of-c-d1-as-a-z-z-graded-r-module-with-the-diff. -/
theorem face_zero_one_map (L : Finset {x // x ≠ a ∧ x ≠ b}) (c : {x // x ≠ a ∧ x ≠ b})
    (hc : c ∉ L) : (W.face a b false true).map L c hc =
      -(W.map _ c.1 ((SkewCube.mem_squareFace_obj (u := false) (v := true) L c).not.2 hc) ≫
        eqToHom (congrArg W.obj
          (SkewCube.insert_squareFace_obj (u := false) (v := true) L c))) := by
  show ((-1 : ℤ) ^ (false.toNat + true.toNat)) • _ = _
  rw [show ((-1 : ℤ) ^ (false.toNat + true.toNat)) = -1 by rfl]
  exact neg_one_smul ℤ _

end Face

/-- The skew square on `{0, 1}` with every vertex `ℤ` and zero edges. -/
abbrev zeroSquare : SkewCube (Fin 2) (ModuleCat.{0} ℤ) where
  obj _ := ModuleCat.of ℤ ℤ
  map _ _ _ := 0
  anticomm _ _ _ _ _ _ _ := by simp

/-- No vertex of degree `2` of the square has the pattern `10`: fails if `faceSummand` drops the
condition `b ∈ L ↔ v`.
Catalogue: qt-con-decomposition-of-c-d1-as-a-z-z-graded-r-module-with-the-diff. -/
theorem faceSummand_oneZero_two : zeroSquare.faceSummand 0 1 true false 2 = ⊥ := by
  refine iSup_eq_bot.2 fun L => iSup_eq_bot.2 fun h => absurd h.2 ?_
  have key : ∀ L : Finset (Fin 2), L.card = 2 → (1 : Fin 2) ∈ L := by decide
  have hc : L.1.card = 2 := by exact_mod_cast L.2
  simp [key L.1 hc]

/-- The summand `01` in degree `1` (the vertex `{1}`) is nonzero: fails for a summand that is
always `0` (e.g. the conditions on `a`, `b` read the wrong way round).
Catalogue: qt-con-decomposition-of-c-d1-as-a-z-z-graded-r-module-with-the-diff. -/
theorem faceSummand_zeroOne_one_ne_bot : zeroSquare.faceSummand 0 1 false true 1 ≠ ⊥ := by
  intro h
  have hmem : (biproduct.ι (fun L : {L : Finset (Fin 2) // (L.card : ℤ) = 1} => zeroSquare.obj L.1)
      ⟨{1}, by simp⟩).hom (1 : ℤ) ∈ zeroSquare.faceSummand 0 1 false true 1 :=
    Submodule.mem_iSup_of_mem ⟨{1}, by simp⟩
      (Submodule.mem_iSup_of_mem (by decide) (LinearMap.mem_range_self _ _))
  rw [h, Submodule.mem_bot] at hmem
  have key : biproduct.ι (fun L : {L : Finset (Fin 2) // (L.card : ℤ) = 1} => zeroSquare.obj L.1)
      ⟨{1}, by simp⟩ ≫ biproduct.π _ ⟨{1}, by simp⟩ = 𝟙 _ := by simp
  have := congrArg (fun g => g.hom (1 : ℤ)) key
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply,
    hmem, map_zero] at this
  exact absurd this (show (0 : ℤ) ≠ 1 by decide)

section Tangency

variable {I : Type} [DecidableEq I] [Fintype I] {R : Type} [CommRing R]
  {W : SkewCube I (ModuleCat.{0} R)} {a b : I} {gr : ∀ n : ℤ, ℤ → Submodule ℤ (W.complexX n)}

/-- `X₂` contains the summand `00`: fails if `X₂` is only the image of `d`.
Catalogue: qt-con-the-submodules-x1-x2-x3-of-c-d1. -/
theorem faceSummand_le_tangencyX₂ (n : ℤ) :
    W.faceSummand a b false false n ≤ W.tangencyX₂ a b n :=
  le_sup_left

/-- `dw ∈ X₂` for `w` in the summand `00` one degree down: fails if the `dw` term of `X₂` is
dropped (then `X₂` is not a subcomplex).
Catalogue: qt-con-the-submodules-x1-x2-x3-of-c-d1. -/
theorem d_mem_tangencyX₂ (n : ℤ) (w : W.complexX (n - 1))
    (hw : w ∈ W.faceSummand a b false false (n - 1)) :
    (W.complex.d (n - 1) n).hom w ∈ W.tangencyX₂ a b n :=
  Submodule.mem_sup_right (S := W.faceSummand a b false false n) ⟨w, hw, rfl⟩

end Tangency

/-- The skew square on `{0, 1}` with every vertex `ℤ` and edges `±1`: the edge `{0} → {0, 1}`
along `1` is `−1`, the others `+1`, so the square anticommutes. -/
abbrev signSquare : SkewCube (Fin 2) (ModuleCat.{0} ℤ) where
  obj _ := ModuleCat.of ℤ ℤ
  map L c _ := if c = 1 ∧ 0 ∈ L then -𝟙 _ else 𝟙 _
  anticomm L a b ha hb hab hba := by
    obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ : L = ∅ ∧ (a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0) := by
      clear hba; revert ha hb hab; revert L a b; decide
    all_goals simp

lemma card_singleton_zero_of_univ {p q : ℤ} (hpq : p + -1 = q)
    (L : {L : Finset (Fin 2) // (L.card : ℤ) = p}) (h : L.1 = Finset.univ) :
    (({0} : Finset (Fin 2)).card : ℤ) = q := by
  have := L.2; rw [h] at this; simp at this; simp; omega

/-- The components of `β` on `signSquare`: `−1 : V({0, 1}) → V({0})`, the inverse of the edge
`ψ₄ : V({0}) → V({0, 1})`, zero on the other vertices. -/
def betaV (p q : ℤ) (hpq : p + -1 = q) : signSquare.complexX p ⟶ signSquare.complexX q :=
  biproduct.desc fun L => if h : L.1 = Finset.univ then
    -biproduct.ι (fun L' : {L' : Finset (Fin 2) // (L'.card : ℤ) = q} => signSquare.obj L'.1)
      ⟨{0}, card_singleton_zero_of_univ hpq L h⟩ else 0

/-- `β` on `signSquare` as a cochain of degree `−1`. -/
def betaCochain :
    CochainComplex.HomComplex.Cochain signSquare.complex signSquare.complex (-1) :=
  CochainComplex.HomComplex.Cochain.mk betaV

lemma ι_betaV (p q : ℤ) (hpq : p + -1 = q) (L) :
    biproduct.ι (fun L : {L : Finset (Fin 2) // (L.card : ℤ) = p} => signSquare.obj L.1) L ≫
      betaV p q hpq = if h : L.1 = Finset.univ then
    -biproduct.ι (fun L' : {L' : Finset (Fin 2) // (L'.card : ℤ) = q} => signSquare.obj L'.1)
      ⟨{0}, card_singleton_zero_of_univ hpq L h⟩ else 0 :=
  biproduct.ι_desc _ _

lemma card_univ_two : ((Finset.univ : Finset (Fin 2)).card : ℤ) = 1 + 1 := by simp

lemma eps_mem_frobeniusGrading :
    (DualNumber.eps : DualNumber GroundRing) ∈ frobeniusGrading (-1) := by
  show (DualNumber.eps : DualNumber GroundRing).fst ∈ GroundRing.grading (-1 - 1) ∧
    (DualNumber.eps : DualNumber GroundRing).snd ∈ GroundRing.grading (-1 + 1)
  rw [DualNumber.fst_eps, DualNumber.snd_eps, show (-1 : ℤ) + 1 = 0 by norm_num]
  exact ⟨zero_mem _, SetLike.GradedOne.one_mem⟩

section FaceInclusion

variable {I : Type} [DecidableEq I] [Fintype I] {B : Type*} [Category B] [Preadditive B]
  [HasFiniteBiproducts B] (W : SkewCube I B) {a b : I}

@[reassoc]
lemma ι_faceInclusion (hab : a ≠ b) (u v : Bool) (m : ℤ)
    (K : {K : Finset {x // x ≠ a ∧ x ≠ b} // (K.card : ℤ) = m}) :
    biproduct.ι (fun K : {K : Finset {x // x ≠ a ∧ x ≠ b} // (K.card : ℤ) = m} =>
      (W.face a b u v).obj K.1) K ≫ W.faceInclusion hab u v m =
    biproduct.ι (fun L : {L : Finset I // (L.card : ℤ) = m + u.toNat + v.toNat} => W.obj L.1)
      ⟨(CommCube.squareFace a b u v).obj K.1, by rw [SkewCube.card_squareFace_obj hab, K.2]⟩ :=
  biproduct.ι_desc _ _

@[reassoc]
lemma ι_eqToHom_complexX {n n' : ℤ} (h : n = n') (L : {L : Finset I // (L.card : ℤ) = n}) :
    biproduct.ι (fun L : {L : Finset I // (L.card : ℤ) = n} => W.obj L.1) L ≫
      eqToHom (congrArg W.complexX h) =
    biproduct.ι (fun L : {L : Finset I // (L.card : ℤ) = n'} => W.obj L.1) ⟨L.1, h ▸ L.2⟩ := by
  subst h
  rw [eqToHom_refl, Category.comp_id]

lemma ι_complex_d_π {i j : ℤ} (h : i + 1 = j) (L : {L : Finset I // (L.card : ℤ) = i})
    (L' : {L : Finset I // (L.card : ℤ) = j}) :
    biproduct.ι (fun L : {L : Finset I // (L.card : ℤ) = i} => W.obj L.1) L ≫ W.complex.d i j ≫
      biproduct.π (fun L : {L : Finset I // (L.card : ℤ) = j} => W.obj L.1) L' =
      ∑ c, W.edge c L.1 L'.1 := by
  subst h
  dsimp only [SkewCube.complex]
  rw [CochainComplex.of_d, SkewCube.complexD, biproduct.matrix_π, biproduct.ι_desc]

/-- The range of the inclusion of the face complex `C^m(D1(∗uv))` is the summand
`faceSummand a b u v (m + u + v)` of `C(D1)`: fails if `faceInclusion` sends the summand of `L`
elsewhere than the vertex `L ∪ {a | u} ∪ {b | v}`, or misses vertices of the summand.
Catalogue: qt-con-decomposition-of-c-d1-as-a-z-z-graded-r-module-with-the-diff. -/
theorem range_faceInclusion {R : Type} [CommRing R] (W : SkewCube I (ModuleCat.{0} R))
    (hab : a ≠ b) (u v : Bool) (m : ℤ) :
    LinearMap.range (W.faceInclusion hab u v m).hom =
      W.faceSummand a b u v (m + u.toNat + v.toNat) := by
  have hmem : ∀ K : {K : Finset {x // x ≠ a ∧ x ≠ b} // (K.card : ℤ) = m},
      decide (a ∈ (CommCube.squareFace a b u v).obj K.1) = u ∧
        decide (b ∈ (CommCube.squareFace a b u v).obj K.1) = v := fun K => by
    constructor
    · cases u
      · simpa using SkewCube.left_notMem_squareFace_obj hab v K.1
      · rw [← SkewCube.insert_left_squareFace_obj]; simp
    · cases v
      · simpa using SkewCube.right_notMem_squareFace_obj hab u K.1
      · rw [← SkewCube.insert_right_squareFace_obj]; simp
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    have hx := congrArg (fun g => (W.faceInclusion hab u v m).hom (g.hom x)) (biproduct.total
      (f := fun K : {K : Finset {x // x ≠ a ∧ x ≠ b} // (K.card : ℤ) = m} =>
        (W.face a b u v).obj K.1))
    simp only [ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.hom_id, LinearMap.id_apply, map_sum] at hx
    rw [← hx]
    refine sum_mem fun K _ => ?_
    have e := congrArg (fun g => g.hom ((biproduct.π (fun K : {K : Finset {x // x ≠ a ∧ x ≠ b} //
      (K.card : ℤ) = m} => (W.face a b u v).obj K.1) K).hom x)) (ι_faceInclusion W hab u v m K)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e
    rw [e]
    exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem (hmem K)
      (LinearMap.mem_range_self _ _))
  · refine iSup_le fun L => iSup_le fun hL => ?_
    obtain ⟨K, rfl⟩ : ∃ K : {K : Finset {x // x ≠ a ∧ x ≠ b} // (K.card : ℤ) = m},
        (⟨(CommCube.squareFace a b u v).obj K.1, by rw [SkewCube.card_squareFace_obj hab, K.2]⟩ :
          {L : Finset I // (L.card : ℤ) = m + u.toNat + v.toNat}) = L := by
      have hK : (CommCube.squareFace a b u v).obj (L.1.subtype fun x => x ≠ a ∧ x ≠ b) = L.1 := by
        ext x
        show x ∈ (L.1.subtype _).map (Function.Embedding.subtype _) ∪
          ((if u then {a} else ∅) ∪ if v then {b} else ∅) ↔ _
        rw [Finset.subtype_map]
        obtain ⟨hLa, hLb⟩ := hL
        cases u <;> cases v <;> by_cases hxa : x = a <;> by_cases hxb : x = b <;>
          simp_all
      refine ⟨⟨L.1.subtype fun x => x ≠ a ∧ x ≠ b, ?_⟩, Subtype.ext hK⟩
      have := SkewCube.card_squareFace_obj hab u v (L.1.subtype fun x => x ≠ a ∧ x ≠ b)
      rw [hK, L.2] at this
      omega
    rintro _ ⟨y, rfl⟩
    exact ⟨(biproduct.ι (fun K : {K : Finset {x // x ≠ a ∧ x ≠ b} // (K.card : ℤ) = m} =>
      (W.face a b u v).obj K.1) K).hom y,
        congrArg (fun g => g.hom y) (ι_faceInclusion W hab u v m K)⟩

/-- `ι_L ≫ π_L′` on `C^n` is `eqToHom` for `L = L′` and `0` otherwise. -/
lemma ι_π_complexX {n : ℤ} (L L' : {L : Finset I // (L.card : ℤ) = n}) :
    biproduct.ι (fun L : {L : Finset I // (L.card : ℤ) = n} => W.obj L.1) L ≫
      biproduct.π (fun L : {L : Finset I // (L.card : ℤ) = n} => W.obj L.1) L' =
    if h : L.1 = L'.1 then eqToHom (congrArg W.obj h) else 0 := by
  rw [biproduct.ι_π]
  by_cases h : L = L'
  · subst h; rw [dif_pos rfl, dif_pos rfl]
  · rw [dif_neg h, dif_neg (fun h' => h (Subtype.ext h'))]

/-- `faceHomA` on the face `∗01` is `+ξ_a` on every vertex. -/
lemma faceHomA_f (hab : a ≠ b) (m : ℤ) : (W.faceHomA hab true).f m =
    biproduct.map fun K : {K : Finset {x // x ≠ a ∧ x ≠ b} // (K.card : ℤ) = m} =>
      W.map _ a (SkewCube.left_notMem_squareFace_obj hab true K.1) ≫
        eqToHom (congrArg W.obj (SkewCube.insert_left_squareFace_obj true K.1)) :=
  rfl

end FaceInclusion

/-- Transport along `eqToHom` and back is the identity. -/
lemma eqToHom_f_eqToHom_f {A B : CochainComplex (ModuleCat.{0} GroundRing) ℤ} (e : A = B)
    (e' : B = A) (n : ℤ) (y : B.X n) :
    ((eqToHom e).f n).hom (((eqToHom e').f n).hom y) = y := by
  subst e
  simp

/-- A map conjugated by `eqToHom`s, applied to a transported element. -/
lemma eqToHom_comp_f_apply {A B C D : CochainComplex (ModuleCat.{0} GroundRing) ℤ} (e₁ : A = B)
    (e₁' : B = A) (f : B ⟶ C) (e₂ e₂' : C = D) (n : ℤ) (y : B.X n) :
    ((eqToHom e₂').f n).hom ((f.f n).hom y) =
      ((eqToHom e₁ ≫ f ≫ eqToHom e₂).f n).hom (((eqToHom e₁').f n).hom y) := by
  subst e₁ e₂
  simp

/-- `X₂` in degree `0` is exactly the summand `00` (no `d` of degree `−1` lands there): fails if
the `d`-term of `X₂` is taken from degree `n + 1`, or `X₂` is a graph over another summand.
Catalogue: qt-con-the-submodules-x1-x2-x3-of-c-d1. -/
theorem tangencyX₂_zero {I : Type} [DecidableEq I] [Fintype I] {R : Type} [CommRing R]
    (W : SkewCube I (ModuleCat.{0} R)) (a b : I) :
    W.tangencyX₂ a b 0 = W.faceSummand a b false false 0 := by
  refine sup_eq_left.2 (Submodule.map_le_iff_le_comap.2 (iSup_le fun L => ?_))
  exfalso
  have := L.2
  omega

section Components

variable {I : Type} [DecidableEq I] [Fintype I] {R : Type} [CommRing R]
  (W : SkewCube I (ModuleCat.{0} R))

/-- Every element of `C^n` is the sum of its components. -/
lemma eq_sum_ι_π {n : ℤ} (x : W.complexX n) :
    ∑ L, (biproduct.ι (fun L : {L : Finset I // (L.card : ℤ) = n} => W.obj L.1) L).hom
      ((biproduct.π (fun L : {L : Finset I // (L.card : ℤ) = n} => W.obj L.1) L).hom x) = x := by
  have hx := congrArg (fun g => g.hom x) (biproduct.total
    (f := fun L : {L : Finset I // (L.card : ℤ) = n} => W.obj L.1))
  simpa only [ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_id, LinearMap.id_apply] using hx

/-- `vertexSpan P` is the set of elements whose component at every `L` lies in `P L`. -/
lemma mem_vertexSpan_iff (P : ∀ L, Submodule R (W.obj L)) {n : ℤ} (x : W.complexX n) :
    x ∈ W.vertexSpan P n ↔ ∀ L : {L : Finset I // (L.card : ℤ) = n},
      (biproduct.π (fun L : {L : Finset I // (L.card : ℤ) = n} => W.obj L.1) L).hom x ∈
        P L.1 := by
  constructor
  · intro hx
    have hle : W.vertexSpan P n ≤ ⨅ L : {L : Finset I // (L.card : ℤ) = n},
        (P L.1).comap (biproduct.π (fun L : {L : Finset I // (L.card : ℤ) = n} =>
          W.obj L.1) L).hom := by
      refine iSup_le fun L => Submodule.map_le_iff_le_comap.2 fun y hy => ?_
      refine Submodule.mem_iInf _ |>.2 fun L' => ?_
      rw [Submodule.mem_comap, ← LinearMap.comp_apply, ← ModuleCat.hom_comp]
      by_cases h : L = L'
      · subst h
        rw [biproduct.ι_π_self]
        exact hy
      · rw [biproduct.ι_π_ne _ h, ModuleCat.hom_zero, LinearMap.zero_apply]
        exact zero_mem _
    exact fun L => Submodule.mem_iInf _ |>.1 (hle hx) L
  · intro h
    rw [← eq_sum_ι_π W x]
    exact sum_mem fun L _ => Submodule.mem_iSup_of_mem L (Submodule.mem_map_of_mem (h L))

/-- An element of the summand `∗uv` has no component off the vertices of pattern `uv`. -/
lemma faceSummand_π_eq_zero {a b : I} {u v : Bool} {n : ℤ} {x : W.complexX n}
    (hx : x ∈ W.faceSummand a b u v n) (L : {L : Finset I // (L.card : ℤ) = n})
    (hL : ¬(decide (a ∈ L.1) = u ∧ decide (b ∈ L.1) = v)) :
    (biproduct.π (fun L : {L : Finset I // (L.card : ℤ) = n} => W.obj L.1) L).hom x = 0 := by
  have hle : W.faceSummand a b u v n ≤
      LinearMap.ker (biproduct.π (fun L : {L : Finset I // (L.card : ℤ) = n} =>
        W.obj L.1) L).hom := by
    refine iSup_le fun L' => iSup_le fun hL' => ?_
    rintro _ ⟨y, rfl⟩
    have hne : L' ≠ L := by rintro rfl; exact hL hL'
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, biproduct.ι_π_ne _ hne,
      ModuleCat.hom_zero, LinearMap.zero_apply]
  exact hle hx

/-- Two different summands `∗uv`, `∗u'v'` of `C^n(D1)` meet in `0`: fails if `faceSummand` drops
one of the two conditions on `a`, `b`.
Catalogue: qt-con-decomposition-of-c-d1-as-a-z-z-graded-r-module-with-the-diff. -/
theorem faceSummand_disjoint {a b : I} {u v u' v' : Bool} (h : (u, v) ≠ (u', v')) (n : ℤ) :
    Disjoint (W.faceSummand a b u v n) (W.faceSummand a b u' v' n) := by
  rw [Submodule.disjoint_def]
  intro x hx hx'
  rw [← eq_sum_ι_π W x]
  refine Finset.sum_eq_zero fun L _ => ?_
  by_cases hL : decide (a ∈ L.1) = u ∧ decide (b ∈ L.1) = v
  · rw [faceSummand_π_eq_zero W hx' L (fun h' => h (by rw [← hL.1, ← hL.2, h'.1, h'.2])),
      map_zero]
  · rw [faceSummand_π_eq_zero W hx L hL, map_zero]

/-- The spans of two vertexwise complementary families are complementary. -/
lemma isCompl_vertexSpan (P Q : ∀ L, Submodule R (W.obj L)) (h : ∀ L, IsCompl (P L) (Q L))
    (n : ℤ) : IsCompl (W.vertexSpan P n) (W.vertexSpan Q n) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x h1 h2
    have h1' := (mem_vertexSpan_iff W P x).1 h1
    have h2' := (mem_vertexSpan_iff W Q x).1 h2
    rw [← eq_sum_ι_π W x]
    refine Finset.sum_eq_zero fun L _ => ?_
    rw [Submodule.disjoint_def.1 (h L.1).disjoint _ (h1' L) (h2' L), map_zero]
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    rw [← eq_sum_ι_π W x]
    refine sum_mem fun L _ => ?_
    have hx : (biproduct.π (fun L : {L : Finset I // (L.card : ℤ) = n} => W.obj L.1) L).hom x ∈
        P L.1 ⊔ Q L.1 := by
      rw [(h L.1).sup_eq_top]; exact Submodule.mem_top
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hx
    rw [← hyz, map_add]
    exact Submodule.add_mem_sup
      (Submodule.mem_iSup_of_mem L (Submodule.mem_map_of_mem hy))
      (Submodule.mem_iSup_of_mem L (Submodule.mem_map_of_mem hz))

/-- The span of a family carried into itself by every edge is carried into itself by `d`. -/
lemma vertexSpan_map_d_le (P : ∀ L, Submodule R (W.obj L))
    (hP : ∀ c L L' y, y ∈ P L → (W.edge c L L').hom y ∈ P L') (n : ℤ) :
    (W.vertexSpan P n).map (W.complex.d n (n + 1)).hom ≤ W.vertexSpan P (n + 1) := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' := (mem_vertexSpan_iff W P x).1 hx
  refine (mem_vertexSpan_iff W P _).2 fun L' => ?_
  erw [← eq_sum_ι_π W x, map_sum, map_sum]
  refine sum_mem fun L _ => ?_
  have key := congrArg (fun g => g.hom ((biproduct.π (fun L : {L : Finset I // (L.card : ℤ) = n} =>
    W.obj L.1) L).hom x)) (ι_complex_d_π W (rfl : n + 1 = n + 1) L L')
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at key
  erw [key, ModuleCat.hom_sum, LinearMap.sum_apply]
  exact sum_mem fun c _ => hP c _ _ _ (hx' L)

/-- An element of `C^n` all of whose components vanish is `0`. -/
lemma eq_zero_of_π_eq_zero {n : ℤ} (x : W.complexX n)
    (h : ∀ L, (biproduct.π (fun L : {L : Finset I // (L.card : ℤ) = n} => W.obj L.1) L).hom x = 0) :
    x = 0 := by
  rw [← eq_sum_ι_π W x]
  exact Finset.sum_eq_zero fun L _ => by rw [h L, map_zero]

/-- The elements of `C^n` with no component at the vertices `L` with `P L`. -/
def offSpan (P : Finset I → Prop) (n : ℤ) : Submodule R (W.complexX n) :=
  ⨅ (L : {L : Finset I // (L.card : ℤ) = n}) (_ : P L.1),
    LinearMap.ker (biproduct.π (fun L : {L : Finset I // (L.card : ℤ) = n} => W.obj L.1) L).hom

/-- Membership in `offSpan`. -/
lemma mem_offSpan {P : Finset I → Prop} {n : ℤ} {x : W.complexX n} :
    x ∈ offSpan W P n ↔ ∀ L : {L : Finset I // (L.card : ℤ) = n}, P L.1 →
      (biproduct.π (fun L : {L : Finset I // (L.card : ℤ) = n} => W.obj L.1) L).hom x = 0 := by
  simp only [offSpan, Submodule.mem_iInf, LinearMap.mem_ker]

/-- A summand `∗uv` has no component off the vertices of pattern `uv`. -/
lemma faceSummand_le_offSpan {a b : I} {u v : Bool} {P : Finset I → Prop}
    (hP : ∀ L, P L → ¬(decide (a ∈ L) = u ∧ decide (b ∈ L) = v)) (n : ℤ) :
    W.faceSummand a b u v n ≤ offSpan W P n := fun _ hx =>
  (mem_offSpan W).2 fun L hL => faceSummand_π_eq_zero W hx L (hP L.1 hL)

/-- Two `offSpan`s covering every vertex meet in `0`. -/
lemma offSpan_inf_offSpan {P Q : Finset I → Prop} (h : ∀ L, P L ∨ Q L) (n : ℤ) :
    offSpan W P n ⊓ offSpan W Q n = ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨hP, hQ⟩
  refine (Submodule.mem_bot R).2 (eq_zero_of_π_eq_zero W x fun L => ?_)
  rcases h L.1 with hL | hL
  · exact (mem_offSpan W).1 hP L hL
  · exact (mem_offSpan W).1 hQ L hL

/-- `X₂ ∩ C(D1(∗11)) = 0`: the summand `00` and its image under `d` have no component at a
vertex containing both `a` and `b` (one edge adds one crossing). Fails if the `d`-term of `X₂` is
taken from another summand (e.g. `01`, whose `d` reaches `11`), or `X₂` contains the summand `11`.
Catalogue: qt-con-the-submodules-x1-x2-x3-of-c-d1. -/
theorem tangencyX₂_inf_faceSummand {a b : I} (hab : a ≠ b) (n : ℤ) :
    W.tangencyX₂ a b n ⊓ W.faceSummand a b true true n = ⊥ := by
  have hS : W.tangencyX₂ a b n ≤ offSpan W (fun L => a ∈ L ∧ b ∈ L) n := by
    refine sup_le (faceSummand_le_offSpan W (fun L hL h => ?_) n) ?_
    · simp [hL.1] at h
    rintro _ ⟨x, hx, rfl⟩
    refine (mem_offSpan W).2 fun L' hL' => ?_
    erw [← eq_sum_ι_π W x, map_sum, map_sum]
    refine Finset.sum_eq_zero fun L _ => ?_
    have key := congrArg (fun g => g.hom ((biproduct.π (fun L : {L : Finset I //
      (L.card : ℤ) = n - 1} => W.obj L.1) L).hom x)) (ι_complex_d_π W (by ring) L L')
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at key
    erw [key, ModuleCat.hom_sum, LinearMap.sum_apply]
    by_cases hL : a ∉ L.1 ∧ b ∉ L.1
    · refine Finset.sum_eq_zero fun c _ => ?_
      rw [SkewCube.edge, dif_neg, ModuleCat.hom_zero, LinearMap.zero_apply]
      rintro ⟨-, he⟩
      have h1 := he ▸ hL'.1
      have h2 := he ▸ hL'.2
      rw [Finset.mem_insert] at h1 h2
      rcases h1 with rfl | h1
      · rcases h2 with h2 | h2
        · exact hab h2.symm
        · exact hL.2 h2
      · exact hL.1 h1
    · rw [faceSummand_π_eq_zero W hx L (by simpa using hL)]
      exact Finset.sum_eq_zero fun c _ => map_zero _
  refine eq_bot_iff.2 ((inf_le_inf_right _ hS).trans (eq_bot_iff.1 ?_))
  rw [inf_comm]
  refine eq_bot_iff.2 ((inf_le_inf_right _ (faceSummand_le_offSpan W
    (P := fun L => ¬(a ∈ L ∧ b ∈ L)) (fun L hL h => hL (by simpa using h)) n)).trans
      (eq_bot_iff.1 (offSpan_inf_offSpan W (fun L => by tauto) n)))

end Components

section CurlComplex

variable {I : Type} [DecidableEq I] [Fintype I] {V : CommCube I GradedModule.{0}}
  (S : V.Splitting) (s : Finset I → I → ℤ)
  (hs : ∀ L a b, a ∉ L → b ∉ L → a ≠ b → s L a * s (insert a L) b + s L b * s (insert b L) a = 0)

/-- An edge of `V ⊗ E` carries an edge-stable family of vertex submodules into itself. -/
lemma twist_edge_mem (Q : ∀ L, Submodule GroundRing (V.obj L).carrier)
    (hQ : ∀ L a, Q L ≤ (Q (insert a L)).comap (V.structureMap L a).toLinearMap)
    (c : I) (L L' : Finset I) (y : (V.obj L).carrier) (hy : y ∈ Q L) :
    ((Khovanov.signTwistCube (V ⋙ GradedModule.toModuleCat) s hs).edge c L L').hom y ∈ Q L' := by
  rw [SkewCube.edge]
  split_ifs with h
  · obtain ⟨hc, rfl⟩ := h
    rw [eqToHom_refl, Category.comp_id]
    show (s L c • (GradedModule.toModuleCat.map (V.structureMap L c))).hom y ∈ _
    show s L c • (V.structureMap L c).toLinearMap y ∈ Q (insert c L)
    exact zsmul_mem (Submodule.mem_comap.1 (hQ L c hy)) (s L c)
  · exact zero_mem _

/-- `C(V ⊗ E) = C(V' ⊗ E) ⊕ C(V'' ⊗ E)` in every degree: fails if `fstComplex` or `sndComplex`
is not the span of its family, or the splitting is not vertexwise complementary.
Catalogue: qt-con-splitting-of-the-i-cube-v-d1-as-v-v-left-twisted-curl,
qt-con-splitting-of-the-i-cube-v-d1-as-v-v-right-twisted-curl. -/
theorem isCompl_fstComplex_sndComplex (n : ℤ) :
    IsCompl (S.fstComplex s hs n) (S.sndComplex s hs n) :=
  isCompl_vertexSpan (Khovanov.signTwistCube (V ⋙ GradedModule.toModuleCat) s hs) S.fst S.snd S.isCompl n

/-- The differential of `C(V ⊗ E)` carries `C^n(V' ⊗ E)` into `C^{n+1}(V' ⊗ E)`: fails if
`fstComplex` is not built from the edge-stable family `V'` (e.g. from an arbitrary family).
Catalogue: qt-con-splitting-of-the-i-cube-v-d1-as-v-v-left-twisted-curl,
qt-con-splitting-of-the-i-cube-v-d1-as-v-v-right-twisted-curl. -/
theorem fstComplex_map_d_le (n : ℤ) :
    (S.fstComplex s hs n).map
        ((Khovanov.signTwistCube (V ⋙ GradedModule.toModuleCat) s hs).complex.d n (n + 1)).hom ≤
      S.fstComplex s hs (n + 1) :=
  vertexSpan_map_d_le (Khovanov.signTwistCube (V ⋙ GradedModule.toModuleCat) s hs) S.fst
    (fun c L L' y hy => twist_edge_mem s hs S.fst S.map_fst c L L' y hy) n

/-- The differential of `C(V ⊗ E)` carries `C^n(V'' ⊗ E)` into `C^{n+1}(V'' ⊗ E)`: fails if
`sndComplex` is not built from the edge-stable family `V''`.
Catalogue: qt-con-splitting-of-the-i-cube-v-d1-as-v-v-left-twisted-curl,
qt-con-splitting-of-the-i-cube-v-d1-as-v-v-right-twisted-curl. -/
theorem sndComplex_map_d_le (n : ℤ) :
    (S.sndComplex s hs n).map
        ((Khovanov.signTwistCube (V ⋙ GradedModule.toModuleCat) s hs).complex.d n (n + 1)).hom ≤
      S.sndComplex s hs (n + 1) :=
  vertexSpan_map_d_le (Khovanov.signTwistCube (V ⋙ GradedModule.toModuleCat) s hs) S.snd
    (fun c L L' y hy => twist_edge_mem s hs S.snd S.map_snd c L L' y hy) n

end CurlComplex

section FaceD

variable {I : Type} [DecidableEq I] [Fintype I] {B : Type*} [Category B] [Preadditive B]
  [HasFiniteBiproducts B] (W : SkewCube I B) {a b : I}

omit [Fintype I] [HasFiniteBiproducts B] in
/-- The face `∗11` keeps the edges `ξ_c` of `W` (sign `(−1)^2`). -/
lemma face_one_one_map (L : Finset {x // x ≠ a ∧ x ≠ b}) (c : {x // x ≠ a ∧ x ≠ b})
    (hc : c ∉ L) : (W.face a b true true).map L c hc =
      W.map _ c.1 ((SkewCube.mem_squareFace_obj (u := true) (v := true) L c).not.2 hc) ≫
        eqToHom (congrArg W.obj
          (SkewCube.insert_squareFace_obj (u := true) (v := true) L c)) := by
  show ((-1 : ℤ) ^ (true.toNat + true.toNat)) • _ = _
  rw [show ((-1 : ℤ) ^ (true.toNat + true.toNat)) = 1 by rfl]
  exact one_smul ℤ _

end FaceD

lemma betaV_mem (p q : ℤ) (hpq : p + -1 = q) (x : signSquare.complexX p) :
    (betaV p q hpq).hom x ∈ signSquare.faceSummand 0 1 true false q := by
  rw [← eq_sum_ι_π signSquare x, map_sum]
  refine sum_mem fun L _ => ?_
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ι_betaV]
  split_ifs with h
  · rw [ModuleCat.hom_neg, LinearMap.neg_apply]
    exact neg_mem (Submodule.mem_iSup_of_mem _
      (Submodule.mem_iSup_of_mem (by simp) (LinearMap.mem_range_self _ _)))
  · rw [ModuleCat.hom_zero, LinearMap.zero_apply]
    exact zero_mem _

/-- The merge map `m` along any map of circles is not zero: it sends `1 ⊗ ⋯ ⊗ 1` to
`1 ⊗ ⋯ ⊗ 1`, on which the product of the counits `a ↦ a₀` is `1`. -/
lemma mulAlong_ne_zero {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (f : ι → κ) :
    mulAlong GroundRing f ≠ 0 := by
  intro h
  let ε : (⨂[GroundRing] _ : κ, DualNumber GroundRing) →ₗ[GroundRing] GroundRing :=
    PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra GroundRing κ GroundRing).compLinearMap
      fun _ => (TrivSqZeroExt.fstHom GroundRing GroundRing GroundRing).toLinearMap)
  have h1 : ε (PiTensorProduct.tprod GroundRing 1) = 1 := by
    simp only [ε]
    rw [PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebra_apply]
    simp
  have h2 : mulAlong GroundRing f (PiTensorProduct.tprod GroundRing 1) =
      PiTensorProduct.tprod GroundRing 1 := by
    rw [mulAlong, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebra_apply]
    simp [PiTensorProduct.one_def]
    rw [← PiTensorProduct.one_def]
    exact one_pow (M := ⨂[GroundRing] _ : κ, DualNumber GroundRing) _
  rw [h, LinearMap.zero_apply] at h2
  rw [← h2, map_zero] at h1
  exact zero_ne_one h1

/-- The merge along any map of circles is nonzero on `1 ⊗ ⋯ ⊗ X ⊗ ⋯ ⊗ 1`: the form
`⊗ a_k ↦ ∏ (fst a_k + snd a_k)` is `1` on its image. -/
lemma mulAlong_update_ne_zero {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (f : ι → κ) (c₀ : ι) :
    mulAlong GroundRing f (PiTensorProduct.tprod GroundRing
      (Function.update (fun _ => (1 : DualNumber GroundRing)) c₀ DualNumber.eps)) ≠ 0 := by
  intro h
  let φ : DualNumber GroundRing →ₗ[GroundRing] GroundRing :=
    (TrivSqZeroExt.fstHom GroundRing GroundRing GroundRing).toLinearMap +
      TrivSqZeroExt.sndHom GroundRing GroundRing
  let Φ : (⨂[GroundRing] _ : κ, DualNumber GroundRing) →ₗ[GroundRing] GroundRing :=
    PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra GroundRing κ GroundRing).compLinearMap
      fun _ => φ)
  have hy : ∀ k, ∏ c, Pi.mulSingle (M := fun _ : κ => DualNumber GroundRing) (f c)
      (Function.update (fun _ => (1 : DualNumber GroundRing)) c₀ DualNumber.eps c) k =
        Pi.mulSingle (M := fun _ : κ => DualNumber GroundRing) (f c₀)
      DualNumber.eps k := by
    intro k
    rw [Finset.prod_eq_single c₀ (fun c _ hc => by simp [Function.update_of_ne hc])
      (fun h => absurd (Finset.mem_univ c₀) h), Function.update_self]
  have h1 : mulAlong GroundRing f (PiTensorProduct.tprod GroundRing
      (Function.update (fun _ => (1 : DualNumber GroundRing)) c₀ DualNumber.eps)) =
        PiTensorProduct.tprod GroundRing
        (Pi.mulSingle (M := fun _ : κ => DualNumber GroundRing) (f c₀) DualNumber.eps) := by
    simp only [mulAlong, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebra_apply, AlgHom.toLinearMap_apply,
      PiTensorProduct.singleAlgHom_apply, ← PiTensorProduct.tprod_prod]
    congr 1
    funext k
    rw [Finset.prod_apply]
    exact hy k
  have h2 : Φ (PiTensorProduct.tprod GroundRing
        (Pi.mulSingle (M := fun _ : κ => DualNumber GroundRing) (f c₀) DualNumber.eps)) = 1 := by
    simp only [Φ, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebra_apply]
    refine Finset.prod_eq_one fun k _ => ?_
    by_cases hk : k = f c₀
    · subst hk; simp [φ]
    · simp [φ, Pi.mulSingle_eq_of_ne hk]
  rw [← h1, h, map_zero] at h2
  exact zero_ne_one h2

section PsiSquare

variable {I : Type} [DecidableEq I] [Fintype I] {B : Type*} [Category B] [Preadditive B]
  [HasFiniteBiproducts B] (W : SkewCube I B) {a b : I}

lemma faceHomA_f' (hab : a ≠ b) (v : Bool) (m : ℤ) : (W.faceHomA hab v).f m =
    biproduct.map fun K : {K : Finset {x // x ≠ a ∧ x ≠ b} // (K.card : ℤ) = m} =>
      W.map _ a (SkewCube.left_notMem_squareFace_obj hab v K.1) ≫
        eqToHom (congrArg W.obj (SkewCube.insert_left_squareFace_obj v K.1)) :=
  rfl

lemma faceHomB_f' (hab : a ≠ b) (u : Bool) (m : ℤ) : (W.faceHomB hab u).f m =
    biproduct.map fun K : {K : Finset {x // x ≠ a ∧ x ≠ b} // (K.card : ℤ) = m} =>
      W.map _ b (SkewCube.right_notMem_squareFace_obj hab u K.1) ≫
        eqToHom (congrArg W.obj (SkewCube.insert_right_squareFace_obj u K.1)) :=
  rfl

omit [Fintype I] [HasFiniteBiproducts B] in
lemma psi_square_vertex (hab : a ≠ b) (K : Finset {x // x ≠ a ∧ x ≠ b}) :
    (W.map _ a (SkewCube.left_notMem_squareFace_obj hab false K) ≫
        eqToHom (congrArg W.obj (SkewCube.insert_left_squareFace_obj false K))) ≫
      W.map _ b (SkewCube.right_notMem_squareFace_obj hab true K) ≫
        eqToHom (congrArg W.obj (SkewCube.insert_right_squareFace_obj true K)) =
    -((W.map _ b (SkewCube.right_notMem_squareFace_obj hab false K) ≫
        eqToHom (congrArg W.obj (SkewCube.insert_right_squareFace_obj false K))) ≫
      W.map _ a (SkewCube.left_notMem_squareFace_obj hab true K) ≫
        eqToHom (congrArg W.obj (SkewCube.insert_left_squareFace_obj true K))) := by
  have hb' : b ∉ insert a ((CommCube.squareFace a b false false).obj K) := by
    rw [SkewCube.insert_left_squareFace_obj]; exact SkewCube.right_notMem_squareFace_obj hab true K
  have ha' : a ∉ insert b ((CommCube.squareFace a b false false).obj K) := by
    rw [SkewCube.insert_right_squareFace_obj]; exact SkewCube.left_notMem_squareFace_obj hab true K
  simp only [Category.assoc]
  rw [W.eqToHom_comp_map_assoc (SkewCube.insert_left_squareFace_obj false K) b _ hb',
    W.eqToHom_comp_map_assoc (SkewCube.insert_right_squareFace_obj false K) a _ ha']
  simp only [eqToHom_trans]
  have := congrArg (· ≫ eqToHom (congrArg W.obj ((congrArg (insert b)
      (SkewCube.insert_left_squareFace_obj false K)).trans
        (SkewCube.insert_right_squareFace_obj true K))))
    (W.anticomm _ a b (SkewCube.left_notMem_squareFace_obj hab false K)
      (SkewCube.right_notMem_squareFace_obj hab false K) hb' ha')
  simp only [Preadditive.add_comp, Category.assoc, eqToHom_trans, zero_comp] at this
  exact eq_neg_of_add_eq_zero_left this

end PsiSquare

/-- The vertices of `tangencyCube` by their pattern at `a = 0`, `b = 1`. -/
@[reducible] def tVert : Bool → Bool → ModuleCat.{0} GroundRing
  | false, false => ModuleCat.of GroundRing (DualNumber GroundRing)
  | true, false => ModuleCat.of GroundRing (DualNumber GroundRing × DualNumber GroundRing)
  | false, true => ModuleCat.of GroundRing (DualNumber GroundRing × DualNumber GroundRing)
  | true, true => ModuleCat.of GroundRing (DualNumber GroundRing)

/-- `Δ(z) = z ⊗ X + zX ⊗ 1`, as `(Xz, z)`. -/
def tComul : DualNumber GroundRing →ₗ[GroundRing] DualNumber GroundRing × DualNumber GroundRing :=
  (LinearMap.mulLeft GroundRing DualNumber.eps).prod LinearMap.id

/-- `m(x ⊗ 1 + y ⊗ X) = x + Xy`. -/
def tMul : DualNumber GroundRing × DualNumber GroundRing →ₗ[GroundRing] DualNumber GroundRing :=
  LinearMap.id.coprod (LinearMap.mulLeft GroundRing DualNumber.eps)

/-- The structure maps of `tangencyCube` by pattern. -/
def tMap : ∀ u v u' v' : Bool, tVert u v ⟶ tVert u' v'
  | false, false, false, false => 𝟙 _
  | false, false, false, true => ModuleCat.ofHom tComul
  | false, false, true, false => ModuleCat.ofHom tComul
  | false, false, true, true => 0
  | false, true, false, false => 0
  | false, true, false, true => -𝟙 _
  | false, true, true, false => 0
  | false, true, true, true => -ModuleCat.ofHom tMul
  | true, false, false, false => 0
  | true, false, false, true => 0
  | true, false, true, false => -𝟙 _
  | true, false, true, true => ModuleCat.ofHom tMul
  | true, true, false, false => 0
  | true, true, false, true => 0
  | true, true, true, false => 0
  | true, true, true, true => 𝟙 _

/-- Identifications of vertices with the same pattern. -/
def tId : ∀ u v u' v' : Bool, tVert u v ⟶ tVert u' v'
  | false, false, false, false => 𝟙 _
  | false, false, false, true => 0
  | false, false, true, false => 0
  | false, false, true, true => 0
  | false, true, false, false => 0
  | false, true, false, true => 𝟙 _
  | false, true, true, false => 0
  | false, true, true, true => 0
  | true, false, false, false => 0
  | true, false, false, true => 0
  | true, false, true, false => 𝟙 _
  | true, false, true, true => 0
  | true, true, false, false => 0
  | true, true, false, true => 0
  | true, true, true, false => 0
  | true, true, true, true => 𝟙 _

/-- The vertex of `L` by its pattern at `0, 1`. -/
abbrev tObj (L : Finset (Fin 3)) : ModuleCat.{0} GroundRing :=
  tVert (decide ((0 : Fin 3) ∈ L)) (decide ((1 : Fin 3) ∈ L))

lemma tId_self (u v : Bool) : tId u v u v = 𝟙 _ := by cases u <;> cases v <;> rfl

lemma eqToHom_tObj {L L' : Finset (Fin 3)} (e : L = L') :
    eqToHom (congrArg tObj e) = tId (decide ((0 : Fin 3) ∈ L)) (decide ((1 : Fin 3) ∈ L))
      (decide ((0 : Fin 3) ∈ L')) (decide ((1 : Fin 3) ∈ L')) := by
  subst e
  exact (tId_self _ _).symm

lemma tSquare (a b : Fin 3) (hab : a ≠ b) (u v u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄ : Bool)
    (ha₀ : a = 0 → u = false) (ha₁ : a = 1 → v = false)
    (hb₀ : b = 0 → u = false) (hb₁ : b = 1 → v = false)
    (h₁ : u₁ = (decide ((0 : Fin 3) = a) || u)) (h₁' : v₁ = (decide ((1 : Fin 3) = a) || v))
    (h₂ : u₂ = (decide ((0 : Fin 3) = b) || u)) (h₂' : v₂ = (decide ((1 : Fin 3) = b) || v))
    (h₃ : u₃ = (decide ((0 : Fin 3) = b) || u₁)) (h₃' : v₃ = (decide ((1 : Fin 3) = b) || v₁))
    (h₄ : u₄ = (decide ((0 : Fin 3) = a) || u₂)) (h₄' : v₄ = (decide ((1 : Fin 3) = a) || v₂)) :
    tMap u v u₁ v₁ ≫ tMap u₁ v₁ u₃ v₃ +
      tMap u v u₂ v₂ ≫ tMap u₂ v₂ u₄ v₄ ≫ tId u₄ v₄ u₃ v₃ = 0 := by
  cases u <;> cases v <;> fin_cases a <;> fin_cases b <;>
    simp at hab ha₀ ha₁ hb₀ hb₁ h₁ h₁' h₂ h₂' h₃ h₃' h₄ h₄' <;> subst_vars <;>
    dsimp only [tMap, tId] <;>
    simp only [Category.comp_id, Category.id_comp, Preadditive.neg_comp,
      Preadditive.comp_neg, comp_zero, zero_comp, add_zero, zero_add, neg_neg, add_neg_cancel,
      neg_add_cancel]

/-- The tangency cube `tangencyCube`: the skew cube on `I = {a, b, c} = {0, 1, 2}` with vertex
`A` at the patterns `00`, `11` and `A × A = A ⊗ A` at `10`, `01` (of `a, b`), edges `Δ` and `m`
along `a` and `b` (the square of saddles of the tangency move, `−m` on `01 → 11`), and `±𝟙` along
the crossing `c` off `{a, b}`, with the Koszul sign `(−1)^{u+v}`; so `d' = ∂_c ≠ 0`. -/
abbrev tangencyCube : SkewCube (Fin 3) (ModuleCat.{0} GroundRing) where
  obj := tObj
  map L c _ := tMap _ _ _ _
  anticomm L a b ha hb hab hba := by
    rw [eqToHom_tObj (Finset.insert_comm a b L)]
    have hab' : a ≠ b := fun h => hab (h ▸ Finset.mem_insert_self a L)
    exact tSquare a b hab' _ _ _ _ _ _ _ _ _ _ (fun h => by subst h; simpa using ha)
      (fun h => by subst h; simpa using ha) (fun h => by subst h; simpa using hb)
      (fun h => by subst h; simpa using hb) (by simp [Bool.decide_or])
      (by simp [Bool.decide_or]) (by simp [Bool.decide_or]) (by simp [Bool.decide_or])
      (by simp [Bool.decide_or]) (by simp [Bool.decide_or]) (by simp [Bool.decide_or])
      (by simp [Bool.decide_or])

lemma ι_eq_eqToHom_comp {I : Type} [DecidableEq I] [Fintype I] {B : Type*}
    [Category B] [Preadditive B] [HasFiniteBiproducts B] (W : SkewCube I B) {n : ℤ}
    {S S' : Finset I} (e : S = S') (h : (S.card : ℤ) = n) (h' : (S'.card : ℤ) = n) :
    biproduct.ι (fun L : {L : Finset I // (L.card : ℤ) = n} => W.obj L.1) ⟨S, h⟩ =
      eqToHom (congrArg W.obj e) ≫
        biproduct.ι (fun L : {L : Finset I // (L.card : ℤ) = n} => W.obj L.1) ⟨S', h'⟩ := by
  subst e
  rw [eqToHom_refl, Category.id_comp]

/-- `β` on the vertices: `x ↦ (x, 0) = x ⊗ 1 : A → A ⊗ A` from the pattern `11` to `10`. -/
def bMap : ∀ u v u' v' : Bool, tVert u v ⟶ tVert u' v'
  | true, true, true, false => ModuleCat.ofHom (LinearMap.inl GroundRing _ _)
  | false, false, _, _ => 0
  | false, true, _, _ => 0
  | true, false, _, _ => 0
  | true, true, false, _ => 0
  | true, true, true, true => 0

lemma bMap_eq_zero_of_src {u v : Bool} (h : ¬(u = true ∧ v = true)) (u' v' : Bool) :
    bMap u v u' v' = 0 := by
  cases u <;> cases v <;> cases u' <;> cases v' <;> first | rfl | simp at h

lemma bMap_eq_zero_of_tgt (u v : Bool) {u' v' : Bool} (h : ¬(u' = true ∧ v' = false)) :
    bMap u v u' v' = 0 := by
  cases u <;> cases v <;> cases u' <;> cases v' <;> first | rfl | simp at h

lemma card_erase_one {p q : ℤ} (hpq : p + -1 = q) (L : {L : Finset (Fin 3) // (L.card : ℤ) = p})
    (h : (1 : Fin 3) ∈ L.1) : ((L.1.erase 1).card : ℤ) = q := by
  have h1 := Finset.card_pos.2 ⟨1, h⟩
  have h2 := L.2
  rw [Finset.card_erase_of_mem h]
  omega

/-- The components of `β` on `tangencyCube`. -/
def betaTV (p q : ℤ) (hpq : p + -1 = q) : tangencyCube.complexX p ⟶ tangencyCube.complexX q :=
  biproduct.desc fun L => if h : (1 : Fin 3) ∈ L.1 then bMap _ _ _ _ ≫
    biproduct.ι (fun L' : {L' : Finset (Fin 3) // (L'.card : ℤ) = q} => tangencyCube.obj L'.1)
      ⟨L.1.erase 1, card_erase_one hpq L h⟩ else 0

lemma ι_betaTV (p q : ℤ) (hpq : p + -1 = q) (L : {L : Finset (Fin 3) // (L.card : ℤ) = p}) :
    biproduct.ι (fun L : {L : Finset (Fin 3) // (L.card : ℤ) = p} => tangencyCube.obj L.1) L ≫
      betaTV p q hpq = if h : (1 : Fin 3) ∈ L.1 then bMap _ _ _ _ ≫
    biproduct.ι (fun L' : {L' : Finset (Fin 3) // (L'.card : ℤ) = q} => tangencyCube.obj L'.1)
      ⟨L.1.erase 1, card_erase_one hpq L h⟩ else 0 :=
  biproduct.ι_desc _ _

lemma betaTV_mem (p q : ℤ) (hpq : p + -1 = q) (x : tangencyCube.complexX p) :
    (betaTV p q hpq).hom x ∈ tangencyCube.faceSummand 0 1 true false q := by
  rw [← eq_sum_ι_π tangencyCube x, map_sum]
  refine sum_mem fun L _ => ?_
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ι_betaTV]
  split_ifs with h
  · by_cases ht : decide ((0 : Fin 3) ∈ L.1.erase 1) = true ∧
        decide ((1 : Fin 3) ∈ L.1.erase 1) = false
    · rw [ModuleCat.hom_comp, LinearMap.comp_apply]
      exact Submodule.mem_iSup_of_mem _
        (Submodule.mem_iSup_of_mem ht (LinearMap.mem_range_self _ _))
    · rw [bMap_eq_zero_of_tgt _ _ ht, zero_comp, ModuleCat.hom_zero, LinearMap.zero_apply]
      exact zero_mem _
  · rw [ModuleCat.hom_zero, LinearMap.zero_apply]
    exact zero_mem _

lemma tComm_key (u v u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄ : Bool) (hu : u = true) (hv : v = true)
    (h₁ : u₁ = true) (h₁' : v₁ = false) (h₂ : u₂ = true) (h₂' : v₂ = false)
    (h₃ : u₃ = true) (h₃' : v₃ = true) (h₄ : u₄ = true) (h₄' : v₄ = false)
    {Z : ModuleCat.{0} GroundRing} (X : tVert u₂ v₂ ⟶ Z) :
    bMap u v u₁ v₁ ≫ tMap u₁ v₁ u₂ v₂ ≫ X =
      -(tMap u v u₃ v₃ ≫ bMap u₃ v₃ u₄ v₄ ≫ tId u₄ v₄ u₂ v₂ ≫ X) := by
  subst_vars
  simp only [bMap, tMap, tId, Category.comp_id, Category.id_comp, Preadditive.comp_neg,
    Preadditive.neg_comp]

lemma tPsi_key (u v u₁ v₁ u₂ v₂ : Bool) (hu : u = true) (hv : v = true)
    (h₁ : u₁ = true) (h₁' : v₁ = false) (h₂ : u₂ = true) (h₂' : v₂ = true)
    {Z : ModuleCat.{0} GroundRing} (X : tVert u v ⟶ Z) :
    bMap u v u₁ v₁ ≫ tMap u₁ v₁ u₂ v₂ ≫ tId u₂ v₂ u v ≫ X = X := by
  subst_vars
  change ModuleCat.ofHom (LinearMap.inl GroundRing _ _) ≫ ModuleCat.ofHom tMul ≫ 𝟙 _ ≫ X = X
  rw [Category.id_comp, ← Category.assoc, ← ModuleCat.ofHom_comp, tMul, LinearMap.coprod_inl]
  exact Category.id_comp X

lemma eqToHom_tangencyCube {L L' : Finset (Fin 3)} (e : L = L') :
    eqToHom (congrArg tangencyCube.obj e) = tId (decide ((0 : Fin 3) ∈ L))
      (decide ((1 : Fin 3) ∈ L)) (decide ((0 : Fin 3) ∈ L')) (decide ((1 : Fin 3) ∈ L')) :=
  eqToHom_tObj e

lemma eps_mul_mem_frobeniusGrading {j : ℤ} {y : DualNumber GroundRing}
    (hy : y ∈ frobeniusGrading j) : DualNumber.eps * y ∈ frobeniusGrading (j - 2) := by
  refine ⟨?_, ?_⟩
  · simp only [TrivSqZeroExt.fst_mul, DualNumber.fst_eps, zero_mul]
    exact zero_mem _
  · simp only [TrivSqZeroExt.snd_mul, DualNumber.fst_eps, DualNumber.snd_eps, zero_smul,
      zero_add, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, one_mul]
    have := hy.1
    rwa [show j - 2 + 1 = j - 1 by ring]

/-- The quantum grading of the vertices of `tangencyCube`: `A{u + v}` at the patterns `00`, `11`
and `(A ⊗ A){1}` at `10`, `01`, with `x ⊗ 1 + y ⊗ X ↔ (x, y)`. -/
def vGr : ∀ u v : Bool, ℤ → Submodule ℤ (tVert u v)
  | false, false, j => frobeniusGrading j
  | true, false, j => (frobeniusGrading (j - 2)).prod (frobeniusGrading j)
  | false, true, j => (frobeniusGrading (j - 2)).prod (frobeniusGrading j)
  | true, true, j => frobeniusGrading (j - 2)

lemma tMap_mem (u v u' v' : Bool) {j : ℤ} {y : tVert u v} (hy : y ∈ vGr u v j) :
    (tMap u v u' v').hom y ∈ vGr u' v' j := by
  cases u <;> cases v <;> cases u' <;> cases v' <;>
    first
    | exact zero_mem _
    | exact hy
    | exact neg_mem hy
    | exact ⟨eps_mul_mem_frobeniusGrading hy, hy⟩
    | exact add_mem hy.1 (eps_mul_mem_frobeniusGrading hy.2)
    | exact neg_mem (add_mem hy.1 (eps_mul_mem_frobeniusGrading hy.2))

lemma bMap_mem (u v u' v' : Bool) {j : ℤ} {y : tVert u v} (hy : y ∈ vGr u v j) :
    (bMap u v u' v').hom y ∈ vGr u' v' j := by
  cases u <;> cases v <;> cases u' <;> cases v' <;>
    first
    | exact zero_mem _
    | exact ⟨hy, zero_mem _⟩

/-- The quantum grading of `C(tangencyCube)`, vertex by vertex (as `chainGrading`). -/
def tGr (n j : ℤ) : Submodule ℤ (tangencyCube.complexX n) :=
  ⨆ L : {L : Finset (Fin 3) // (L.card : ℤ) = n}, (vGr _ _ j).map
    (biproduct.ι (fun L : {L : Finset (Fin 3) // (L.card : ℤ) = n} => tangencyCube.obj L.1)
      L).hom.toAddMonoidHom.toIntLinearMap

lemma ι_mem_tGr {n j : ℤ} (L : {L : Finset (Fin 3) // (L.card : ℤ) = n})
    {y : tangencyCube.obj L.1} (hy : y ∈ vGr _ _ j) :
    (biproduct.ι (fun L : {L : Finset (Fin 3) // (L.card : ℤ) = n} => tangencyCube.obj L.1)
      L).hom y ∈ tGr n j :=
  Submodule.mem_iSup_of_mem L (Submodule.mem_map_of_mem hy)

lemma betaTV_tGr (p q : ℤ) (hpq : p + -1 = q) (j : ℤ) {x : tangencyCube.complexX p}
    (hx : x ∈ tGr p j) : (betaTV p q hpq).hom x ∈ tGr q j := by
  refine Submodule.iSup_induction _ (motive := fun x => (betaTV p q hpq).hom x ∈ tGr q j) hx
    ?_ (by rw [map_zero]; exact zero_mem _) fun x y hx hy => by rw [map_add]; exact add_mem hx hy
  rintro L _ ⟨y, hy, rfl⟩
  change (biproduct.ι (fun L : {L : Finset (Fin 3) // (L.card : ℤ) = p} =>
    tangencyCube.obj L.1) L ≫ betaTV p q hpq).hom y ∈ _
  rw [ι_betaTV]
  split_ifs with h
  · exact ι_mem_tGr _ (bMap_mem _ _ _ _ hy)
  · exact zero_mem _

lemma faceSummand_tangencyCube_true_true_one :
    tangencyCube.faceSummand 0 1 true true 1 = ⊥ := by
  refine eq_bot_iff.2 (iSup_le fun L => iSup_le fun hL => ?_)
  exfalso
  obtain ⟨S, hS⟩ := L
  revert hL hS
  revert S
  decide

end Khovanov.InvarianceSanity
