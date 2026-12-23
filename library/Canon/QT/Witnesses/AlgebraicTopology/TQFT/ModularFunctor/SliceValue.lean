import Canon.AlgebraicTopology.TQFT.ModularFunctor.SliceValue
import Mathlib.Analysis.Convex.GaugeRescale

open Set Topology Geometry Geometry.SimplicialComplex

noncomputable section

namespace QT.Witnesses.AlgebraicTopology.TQFT.ModularFunctor.SliceValue

/-- Points of the convex hull of `b '' u` are the convex combinations supported on `u`. -/
lemma mem_convexHull_image_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Type*}
    [AddCommGroup M] [Module ℝ M] [DecidableEq M]
    (b : ι → M) (coord : M → ι → ℝ) (hc1 : ∀ w, coord (∑ i, w i • b i) = w)
    (hc2 : ∀ x, x = ∑ i, coord x i • b i) (u : Finset ι) (x : M) :
    x ∈ convexHull ℝ (↑(u.image b) : Set M) ↔
      (∀ i, 0 ≤ coord x i) ∧ (∀ i ∉ u, coord x i = 0) ∧ ∑ i, coord x i = 1 := by
  constructor
  · intro hx
    refine (convexHull_min (t := {y | (∀ i, 0 ≤ coord y i) ∧ (∀ i ∉ u, coord y i = 0) ∧
      ∑ i, coord y i = 1}) ?_ ?_) hx
    · intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
      have hb : b i = ∑ j, (Pi.single i 1 : ι → ℝ) j • b j := by
        rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
        simp
      rw [hb, mem_ofPred_eq, hc1]
      refine ⟨fun j => ?_, fun j hj => ?_, by simp⟩
      · by_cases h : j = i <;> simp [h]
      · have : j ≠ i := fun h => hj (h ▸ hi)
        simp [this]
    · intro y hy z hz a c ha hc hac
      have hyz : a • y + c • z = ∑ i, (a * coord y i + c * coord z i) • b i := by
        conv_lhs => rw [hc2 y, hc2 z]
        simp only [Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib, add_smul]
      simp only [mem_ofPred_eq] at hy hz ⊢
      rw [hyz, hc1]
      refine ⟨fun i => add_nonneg (mul_nonneg ha (hy.1 i)) (mul_nonneg hc (hz.1 i)),
        fun i hi => by simp [hy.2.1 i hi, hz.2.1 i hi], ?_⟩
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hy.2.2, hz.2.2]
      linarith
  · rintro ⟨h0, hu, h1⟩
    have hsum : ∑ i ∈ u, coord x i = 1 := by
      rw [← h1]; exact Finset.sum_subset (Finset.subset_univ u) (fun i _ hi => hu i hi)
    have hmem := Finset.centerMass_mem_convexHull u (w := coord x) (z := b)
      (fun i _ => h0 i) (by rw [hsum]; norm_num)
      (fun i hi => Finset.mem_coe.2 (Finset.mem_image_of_mem b hi))
    convert hmem
    rw [Finset.centerMass, hsum, inv_one, one_smul]
    conv_lhs => rw [hc2 x]
    exact (Finset.sum_subset (Finset.subset_univ u) (fun i _ hi => by simp [hu i hi])).symm

/-- The six triangles. -/
def tris : Finset (Finset (Fin 6)) :=
  {{0, 1, 3}, {1, 2, 4}, {2, 0, 5}, {1, 4, 3}, {2, 5, 4}, {0, 3, 5}}

/-- The link of vertex `i`, a path of three edges `path i 0 — path i 1 — path i 2 — path i 3`. -/
def path : Fin 6 → Fin 4 → Fin 6 :=
  ![![1, 3, 5, 2], ![2, 4, 3, 0], ![0, 5, 4, 1], ![4, 1, 0, 5], ![5, 2, 1, 3], ![3, 0, 2, 4]]

lemma erase_eq_path : ∀ T ∈ tris, ∀ i ∈ T, ∃ m : Fin 3,
    T.erase i = {path i m.castSucc, path i m.succ} := by decide

lemma insert_path_mem : ∀ (i : Fin 6) (m : Fin 3),
    insert i ({path i m.castSucc, path i m.succ} : Finset (Fin 6)) ∈ tris := by decide

lemma path_ne : ∀ (i : Fin 6) (j : Fin 4), path i j ≠ i := by decide

lemma path_injective : ∀ i : Fin 6, Function.Injective (path i) := by decide

lemma tris_nonempty : ∀ T ∈ tris, T.Nonempty := by decide

lemma exists_tri : ∀ i : Fin 6, ∃ T ∈ tris, i ∈ T := by decide

variable (n : ℕ)

/-- The ambient space `ℝ^{6n}`. -/
abbrev E : Type := EuclideanSpace ℝ (Fin (n * 6))

/-- The vertex `i` of copy `c`. -/
def vtx (ci : Fin n × Fin 6) : E n := EuclideanSpace.single (finProdFinEquiv ci) 1

variable {n}

/-- The coordinate of `x` at vertex `i` of copy `c`. -/
def crd (x : E n) (ci : Fin n × Fin 6) : ℝ := x (finProdFinEquiv ci)

lemma crd_vtx (ci dj : Fin n × Fin 6) : crd (vtx n ci) dj = if dj = ci then 1 else 0 := by
  simp [crd, vtx, PiLp.single_apply, finProdFinEquiv.injective.eq_iff]

lemma crd_sum (w : Fin n × Fin 6 → ℝ) : crd (∑ i, w i • vtx n i) = w := by
  funext dj
  simp only [crd, vtx]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    EuclideanSpace.ofLp_single]
  rw [Finset.sum_eq_single dj (fun b _ hb => by
    simp [Pi.single_apply, finProdFinEquiv.injective.eq_iff, Ne.symm hb]) (by simp)]
  simp

lemma eq_sum_vtx (x : E n) : x = ∑ i, crd x i • vtx n i := by
  ext j
  obtain ⟨dj, rfl⟩ := finProdFinEquiv.surjective j
  have := congrFun (crd_sum (crd x)) dj
  exact this.symm

lemma vtx_injective : Function.Injective (vtx n) := fun a b h => by
  have := congrArg (fun x => crd x b) h
  simp only [crd_vtx, if_true] at this
  by_contra hab
  rw [if_neg (Ne.symm hab)] at this
  exact zero_ne_one this

lemma mem_hull_vtx (U : Finset (Fin n × Fin 6)) (x : E n) :
    x ∈ convexHull ℝ (↑(U.image (vtx n)) : Set (E n)) ↔
      (∀ i, 0 ≤ crd x i) ∧ (∀ i ∉ U, crd x i = 0) ∧ ∑ i, crd x i = 1 :=
  mem_convexHull_image_iff (vtx n) crd crd_sum eq_sum_vtx U x

variable (n)

/-- The abstract faces: nonempty subsets of a triangle of one copy. -/
def absFaces : PreAbstractSimplicialComplex (Fin n × Fin 6) where
  faces := {U | U.Nonempty ∧ ∃ c, ∃ T ∈ tris, U ⊆ T.image (Prod.mk c)}
  isRelLowerSet_faces := fun _ hU => ⟨hU.1, fun _ hVU hV => ⟨hV, hU.2.imp fun _ h =>
    h.imp fun _ h => ⟨h.1, hVU.trans h.2⟩⟩⟩

/-- The complex `Kₙ`. -/
def K : SimplicialComplex ℝ (E n) :=
  ofAffineIndependent ((absFaces n).map (vtx n)) (by
    have hli : LinearIndependent ℝ (vtx n) := by
      have h : ∀ ci, vtx n ci = EuclideanSpace.basisFun (Fin (n * 6)) ℝ (finProdFinEquiv ci) :=
        fun ci => by simp [vtx]
      rw [show vtx n = _ from funext h]
      exact (EuclideanSpace.basisFun (Fin (n * 6)) ℝ).orthonormal.linearIndependent.comp _
        finProdFinEquiv.injective
    refine hli.affineIndependent.range.mono fun x hx => ?_
    simp only [mem_iUnion, Finset.mem_coe] at hx
    obtain ⟨_, ⟨U, -, rfl⟩, hx⟩ := hx
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
    exact mem_range_self k)

variable {n}

lemma mem_K_faces {s : Finset (E n)} :
    s ∈ (K n).faces ↔ ∃ U ∈ (absFaces n).faces, U.image (vtx n) = s := by
  simp [K, ofAffineIndependent, PreAbstractSimplicialComplex.map]

lemma K_faces_finite : (K n).faces.Finite :=
  (Set.finite_univ.image fun U : Finset (Fin n × Fin 6) => U.image (vtx n)).subset
    fun _ h => by obtain ⟨U, -, h⟩ := mem_K_faces.1 h; exact ⟨U, trivial, h⟩

lemma mem_K_space {x : E n} : x ∈ (K n).space ↔ (∀ i, 0 ≤ crd x i) ∧ ∑ i, crd x i = 1 ∧
    ∃ c, ∃ T ∈ tris, ∀ i ∉ T.image (Prod.mk c), crd x i = 0 := by
  simp only [space, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨s, hs, hx⟩
    obtain ⟨U, ⟨-, c, T, hT, hU⟩, rfl⟩ := mem_K_faces.1 hs
    obtain ⟨h0, hz, h1⟩ := (mem_hull_vtx U x).1 hx
    exact ⟨h0, h1, c, T, hT, fun i hi => hz i fun h => hi (hU h)⟩
  · rintro ⟨h0, h1, c, T, hT, hz⟩
    have hne : T.Nonempty := tris_nonempty T hT
    refine ⟨(T.image (Prod.mk c)).image (vtx n), mem_K_faces.2 ⟨_, ⟨hne.image _, c, T, hT,
      subset_rfl⟩, rfl⟩, (mem_hull_vtx _ x).2 ⟨h0, hz, h1⟩⟩

/-- The point `j/3` of `Δ¹`. -/
def q (j : Fin 4) : Fin 2 →₀ ℝ :=
  Finsupp.single 0 (1 - (j : ℝ) / 3) + Finsupp.single 1 ((j : ℝ) / 3)

lemma q_apply0 (j : Fin 4) : q j 0 = 1 - (j : ℝ) / 3 := by simp [q]
lemma q_apply1 (j : Fin 4) : q j 1 = (j : ℝ) / 3 := by simp [q]

lemma ext2 {y z : Fin 2 →₀ ℝ} (h0 : y 0 = z 0) (h1 : y 1 = z 1) : y = z := by
  ext i; fin_cases i <;> assumption

lemma q_injective : Function.Injective q := fun a b h => by
  have := congrArg (fun y => y 1) h
  simp only [q_apply1] at this
  exact Fin.ext (by exact_mod_cast (show ((a : ℕ) : ℝ) = b by linarith))

/-- An edge or vertex of the subdivision: `{j/3 | a ≤ j ≤ b}` with `b ≤ a + 1`. -/
def IsSegFace (s : Finset (Fin 2 →₀ ℝ)) : Prop :=
  ∃ a b : Fin 4, a ≤ b ∧ (b : ℕ) ≤ a + 1 ∧ s = (Finset.Icc a b).image q

lemma Icc_eq (a b : Fin 4) (hab : a ≤ b) (hb : (b : ℕ) ≤ a + 1) :
    Finset.Icc a b = {a, b} := by
  ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩; rw [Fin.ext_iff, Fin.ext_iff]; rw [Fin.le_iff_val_le_val] at h1 h2; omega
  · rintro (rfl | rfl)
    exacts [⟨le_rfl, hab⟩, ⟨hab, le_rfl⟩]

lemma mem_hull_seg (a b : Fin 4) (hab : a ≤ b) (hb : (b : ℕ) ≤ a + 1) (y : Fin 2 →₀ ℝ) :
    y ∈ convexHull ℝ (↑((Finset.Icc a b).image q) : Set (Fin 2 →₀ ℝ)) ↔
      y 0 + y 1 = 1 ∧ (a : ℝ) / 3 ≤ y 1 ∧ y 1 ≤ (b : ℝ) / 3 := by
  rw [Icc_eq a b hab hb, Finset.image_insert, Finset.image_singleton, Finset.coe_insert,
    Finset.coe_singleton, convexHull_pair, segment_eq_image_lineMap]
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast (Fin.le_iff_val_le_val.1 hab)
  constructor
  · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
    simp only [AffineMap.lineMap_apply_module, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, q_apply0, q_apply1]
    refine ⟨by ring, by nlinarith, by nlinarith⟩
  · rintro ⟨h, h1, h2⟩
    by_cases hab2 : (a : ℝ) = b
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ext2 ?_ ?_⟩ <;>
        simp only [AffineMap.lineMap_apply_zero, q_apply0, q_apply1] <;> linarith
    · have hlt : (a : ℝ) < b := lt_of_le_of_ne hab' hab2
      have hb' : (b : ℝ) ≤ a + 1 := by exact_mod_cast hb
      have hba : (b : ℝ) - a = 1 := by
        have : (b : ℕ) = a + 1 := by
          have : (a : ℕ) < b := by exact_mod_cast hlt
          omega
        rw [this]; push_cast; ring
      refine ⟨3 * y 1 - a, ⟨by linarith, by linarith⟩, ext2 ?_ ?_⟩ <;>
        simp only [AffineMap.lineMap_apply_module, Finsupp.coe_add, Finsupp.coe_smul,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, q_apply0, q_apply1]
      · linear_combination (-(1 : ℝ) / 3 * (3 * y 1 - a)) * hba - h
      · linear_combination (1 / 3 * (3 * y 1 - ↑↑a)) * hba

/-- The subdivision of `Δ¹` at `1/3` and `2/3`. -/
def seg : SimplicialComplex ℝ (Fin 2 →₀ ℝ) where
  faces := {s | IsSegFace s}
  isRelLowerSet_faces := by
    rintro _ ⟨a, b, hab, hb, rfl⟩
    refine ⟨(Finset.nonempty_Icc.2 hab).image q, fun t ht hne => ?_⟩
    obtain ⟨u, hu, rfl⟩ := Finset.subset_image_iff.1 ht
    have hune := Finset.image_nonempty.1 hne
    refine ⟨u.min' hune, u.max' hune, u.min'_le_max' hune, ?_, ?_⟩
    · have h1 := Finset.mem_Icc.1 (hu (u.min'_mem hune))
      have h2 := Finset.mem_Icc.1 (hu (u.max'_mem hune))
      rw [Fin.le_iff_val_le_val] at h1 h2; omega
    · congr 1
      ext j
      simp only [Finset.mem_Icc]
      constructor
      · intro hj; exact ⟨u.min'_le j hj, u.le_max' j hj⟩
      · rintro ⟨h1, h2⟩
        have hmin := Finset.mem_Icc.1 (hu (u.min'_mem hune))
        have hmax := Finset.mem_Icc.1 (hu (u.max'_mem hune))
        rw [Fin.le_iff_val_le_val] at h1 h2 hmin hmax
        rcases (show (j : ℕ) = u.min' hune ∨ (j : ℕ) = u.max' hune by omega) with h | h
        · rw [Fin.ext h]; exact u.min'_mem hune
        · rw [Fin.ext h]; exact u.max'_mem hune
  indep := by
    rintro _ ⟨a, b, hab, hb, rfl⟩
    by_cases h : a = b
    · subst h
      have : Subsingleton {x // x ∈ (Finset.Icc a a).image q} := ⟨fun x y => Subtype.ext (by
        have hx := x.2; have hy := y.2
        simp only [Finset.Icc_self, Finset.image_singleton, Finset.mem_singleton] at hx hy
        rw [hx, hy])⟩
      exact affineIndependent_of_subsingleton ℝ _
    · refine (affineIndependent_of_ne ℝ (q_injective.ne h)).range.mono ?_
      intro x hx
      simp only [Finset.mem_coe, Icc_eq a b hab hb, Finset.image_insert, Finset.image_singleton,
        Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  inter_subset_convexHull := by
    rintro _ _ ⟨a, b, hab, hb, rfl⟩ ⟨c, d, hcd, hd, rfl⟩ y ⟨hy1, hy2⟩
    rw [mem_hull_seg a b hab hb] at hy1
    rw [mem_hull_seg c d hcd hd] at hy2
    have hi : (((Finset.Icc a b).image q : Set (Fin 2 →₀ ℝ)) ∩ ((Finset.Icc c d).image q)) =
        ((Finset.Icc (max a c) (min b d)).image q : Set (Fin 2 →₀ ℝ)) := by
      rw [← Finset.coe_inter, ← Finset.image_inter _ _ q_injective]
      congr 2; ext j; simp only [Finset.mem_inter, Finset.mem_Icc, max_le_iff, le_min_iff]; tauto
    rw [hi]
    have hle : max a c ≤ min b d := by
      have had : ((a : ℕ) : ℝ) ≤ d := by linarith
      have hcb : ((c : ℕ) : ℝ) ≤ b := by linarith
      exact le_min (max_le hab (Fin.le_iff_val_le_val.2 (by exact_mod_cast hcb)))
        (max_le (Fin.le_iff_val_le_val.2 (by exact_mod_cast had)) hcd)
    rw [mem_hull_seg _ _ hle (by
      rcases le_total a c with h | h <;> rcases le_total b d with h' | h' <;>
        simp only [max_eq_right, max_eq_left, min_eq_left, min_eq_right, h, h'] <;>
        rw [Fin.le_iff_val_le_val] at * <;> omega)]
    refine ⟨hy1.1, ?_, ?_⟩
    · rcases le_total a c with h | h <;> simp only [max_eq_right, max_eq_left, h] <;> linarith
    · rcases le_total b d with h | h <;> simp only [min_eq_right, min_eq_left, h] <;> linarith

lemma seg_faces_finite : seg.faces.Finite :=
  (Set.finite_univ.image fun ab : Fin 4 × Fin 4 => (Finset.Icc ab.1 ab.2).image q).subset
    fun _ ⟨a, b, _, _, h⟩ => ⟨(a, b), trivial, h.symm⟩

lemma mem_stdSimplex_one_space {y : Fin 2 →₀ ℝ} :
    y ∈ (SimplicialComplex.stdSimplex 1).space ↔ 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 0 + y 1 = 1 := by
  have key : ∀ u : Finset (Fin 2), y ∈ convexHull ℝ
      (↑(u.image fun i => Finsupp.single i (1 : ℝ)) : Set (Fin 2 →₀ ℝ)) ↔
      (∀ i, 0 ≤ y i) ∧ (∀ i ∉ u, y i = 0) ∧ ∑ i, y i = 1 := fun u =>
    mem_convexHull_image_iff (fun i => Finsupp.single i (1 : ℝ)) (fun x i => x i)
      (fun w => funext fun j => by fin_cases j <;> simp [Finsupp.single_apply])
      (fun x => by ext j; simp [Finsupp.finsetSum_apply, Finsupp.single_apply]) u y
  simp only [space, mem_iUnion, exists_prop, SimplicialComplex.stdSimplex, onFinsupp,
    ofAffineIndependent,
    PreAbstractSimplicialComplex.map]
  constructor
  · rintro ⟨_, ⟨u, -, rfl⟩, hy⟩
    obtain ⟨h0, -, h1⟩ := (key u).1 hy
    exact ⟨h0 0, h0 1, by simpa [Fin.sum_univ_two] using h1⟩
  · rintro ⟨h0, h1, h⟩
    refine ⟨_, ⟨Finset.univ, Finset.univ_nonempty, rfl⟩, (key _).2 ⟨fun i => ?_, by simp,
      by simpa [Fin.sum_univ_two] using h⟩⟩
    fin_cases i <;> assumption

lemma seg_space : seg.space = (SimplicialComplex.stdSimplex 1).space := by
  ext y
  rw [mem_stdSimplex_one_space]
  simp only [space, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨_, ⟨a, b, hab, hb, rfl⟩, hy⟩
    obtain ⟨h, h1, h2⟩ := (mem_hull_seg a b hab hb y).1 hy
    have : (b : ℝ) ≤ 3 := by exact_mod_cast (show (b : ℕ) ≤ 3 by omega)
    refine ⟨by linarith, by linarith [show (0 : ℝ) ≤ a from Nat.cast_nonneg _], h⟩
  · rintro ⟨h0, h1, h⟩
    have key : ∀ a : Fin 3, (a : ℝ) / 3 ≤ y 1 → y 1 ≤ ((a : ℝ) + 1) / 3 →
        ∃ s ∈ seg.faces, y ∈ convexHull ℝ (s : Set (Fin 2 →₀ ℝ)) := fun a ha hb =>
      ⟨_, ⟨a.castSucc, a.succ, Fin.castSucc_le_succ a, by simp, rfl⟩,
        (mem_hull_seg _ _ (Fin.castSucc_le_succ a) (by simp) y).2
          ⟨h, by simpa using ha, by simpa using hb⟩⟩
    rcases le_or_gt (y 1) (1 / 3) with h3 | h3
    · exact key 0 (by simpa using h1) (by simpa using h3)
    rcases le_or_gt (y 1) (2 / 3) with h4 | h4
    · exact key 1 (by simp; linarith) (by norm_num; linarith)
    · exact key 2 (by simp; linarith) (by norm_num; linarith)

lemma crd_add (x y : E n) (ci) : crd (x + y) ci = crd x ci + crd y ci := rfl
lemma crd_smul (r : ℝ) (x : E n) (ci) : crd (r • x) ci = r * crd x ci := rfl
lemma crd_finsum {ι : Type*} (t : Finset ι) (f : ι → E n) (ci) :
    crd (∑ j ∈ t, f j) ci = ∑ j ∈ t, crd (f j) ci := by
  simp [crd, WithLp.ofLp_sum, Finset.sum_apply]

lemma crd_injective : Function.Injective (crd : E n → _) := fun x y h => by
  rw [eq_sum_vtx x, eq_sum_vtx y, h]

lemma vtx_mem_image {U : Finset (Fin n × Fin 6)} {z} : vtx n z ∈ U.image (vtx n) ↔ z ∈ U :=
  ⟨fun h => by obtain ⟨a, ha, h⟩ := Finset.mem_image.1 h; exact vtx_injective h ▸ ha,
    fun h => Finset.mem_image_of_mem _ h⟩

lemma mem_link_space {c : Fin n} {i : Fin 6} {x : E n} :
    x ∈ ((K n).link {vtx n (c, i)}).space ↔ (∀ j, 0 ≤ crd x j) ∧ ∑ j, crd x j = 1 ∧
      ∃ m : Fin 3, ∀ j ∉ ({path i m.castSucc, path i m.succ} : Finset (Fin 6)).image (Prod.mk c),
        crd x j = 0 := by
  simp only [space, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨t, ⟨ht, hdis, hut⟩, hx⟩
    obtain ⟨U, -, rfl⟩ := mem_K_faces.1 ht
    obtain ⟨U', ⟨-, c', T', hT', hU'⟩, hU'e⟩ := mem_K_faces.1 hut
    obtain ⟨h0, hz, h1⟩ := (mem_hull_vtx U x).1 hx
    have hw : (c, i) ∈ U' := vtx_mem_image.1 (hU'e ▸ Finset.mem_union_left _ (by simp))
    obtain ⟨i', hi', hci⟩ := Finset.mem_image.1 (hU' hw)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hci
    obtain ⟨m, hm⟩ := erase_eq_path T' hT' i' hi'
    refine ⟨h0, h1, m, fun j hj => hz j fun hjU => hj ?_⟩
    have hjU' : j ∈ U' := vtx_mem_image.1 (hU'e ▸ Finset.mem_union_right _ (by
      exact Finset.mem_image_of_mem _ hjU))
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (hU' hjU')
    have hki : k ≠ i' := by
      rintro rfl
      exact Finset.disjoint_left.1 hdis (Finset.mem_singleton_self _)
        (Finset.mem_image_of_mem _ hjU)
    rw [← hm]
    exact Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hki, hk⟩)
  · rintro ⟨h0, h1, m, hz⟩
    set ed : Finset (Fin 6) := {path i m.castSucc, path i m.succ}
    have hins : insert i ed ∈ tris := insert_path_mem i m
    have hi : i ∉ ed := by
      simp only [ed, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(path_ne i _).symm, (path_ne i _).symm⟩
    refine ⟨(ed.image (Prod.mk c)).image (vtx n), ⟨mem_K_faces.2 ⟨_, ⟨by simp [ed], c, _, hins,
      Finset.image_subset_image (Finset.subset_insert _ _)⟩, rfl⟩, ?_, mem_K_faces.2
      ⟨(insert i ed).image (Prod.mk c), ⟨by simp, c, _, hins, subset_rfl⟩, ?_⟩⟩,
      (mem_hull_vtx _ x).2 ⟨h0, hz, h1⟩⟩
    · rw [Finset.disjoint_singleton_left, vtx_mem_image]
      intro h; obtain ⟨k, hk, hck⟩ := Finset.mem_image.1 h
      obtain ⟨-, rfl⟩ := Prod.mk.inj hck; exact hi hk
    · rw [Finset.image_insert, Finset.image_insert, Finset.insert_eq]

/-- The piecewise-affine coefficients of the subdivided `Δ¹` on its edge `m`. -/
def pcA (m : Fin 3) (j : Fin 4) : ℝ :=
  if j = m.castSucc then (m : ℝ) + 1 else if j = m.succ then -(m : ℝ) else 0
/-- Slopes of `pc`. -/
def pcB (m : Fin 3) (j : Fin 4) : ℝ := if j = m.castSucc then -3 else if j = m.succ then 3 else 0
/-- The barycentric coordinate of `u` with respect to vertex `j/3`, on the edge `m`. -/
def pc (m : Fin 3) (u : ℝ) (j : Fin 4) : ℝ := pcA m j + pcB m j * u
/-- The edge containing `u`. -/
def piece (u : ℝ) : Fin 3 := if u ≤ 1 / 3 then 0 else if u ≤ 2 / 3 then 1 else 2
/-- The barycentric coordinates of `u ∈ [0, 1]` on the subdivision. -/
def coef (u : ℝ) : Fin 4 → ℝ := pc (piece u) u

lemma coef_eq {m : Fin 3} {u : ℝ} (h1 : (m : ℝ) / 3 ≤ u) (h2 : u ≤ ((m : ℝ) + 1) / 3) :
    coef u = pc m u := by
  funext j
  unfold coef piece
  split_ifs with h3 h4 <;> fin_cases m <;> fin_cases j <;> simp [pc, pcA, pcB] at * <;> linarith

lemma piece_bounds {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    ((piece u : Fin 3) : ℝ) / 3 ≤ u ∧ u ≤ ((piece u : ℝ) + 1) / 3 := by
  unfold piece; split_ifs with h3 h4 <;> simp <;> constructor <;> linarith

lemma pc_sum (m : Fin 3) (u : ℝ) : ∑ j, pc m u j = 1 := by
  rw [Fin.sum_univ_four]; fin_cases m <;> simp [pc, pcA, pcB] <;> ring

lemma pc_sum_pos (m : Fin 3) (u : ℝ) : ∑ j : Fin 4, pc m u j * ((j : ℝ) / 3) = u := by
  rw [Fin.sum_univ_four]; fin_cases m <;> simp [pc, pcA, pcB] <;> ring

lemma pc_nonneg {m : Fin 3} {u : ℝ} (h1 : (m : ℝ) / 3 ≤ u) (h2 : u ≤ ((m : ℝ) + 1) / 3)
    (j : Fin 4) : 0 ≤ pc m u j := by
  fin_cases m <;> fin_cases j <;> simp [pc, pcA, pcB] at * <;> linarith

/-- The affine map `y ↦ ∑ⱼ (αⱼ + βⱼ y₁) vⱼ`. -/
def affG (α β : Fin 4 → ℝ) (v : Fin 4 → E n) : (Fin 2 →₀ ℝ) →ᵃ[ℝ] E n :=
  ((Finsupp.lapply 1).smulRight (∑ j, β j • v j)).toAffineMap + AffineMap.const ℝ _ (∑ j, α j • v j)

lemma affG_apply (α β : Fin 4 → ℝ) (v : Fin 4 → E n) (y : Fin 2 →₀ ℝ) :
    affG α β v y = ∑ j, (α j + β j * y 1) • v j := by
  show (y 1 • ∑ j, β j • v j) + ∑ j, α j • v j = _
  simp only [Finset.smul_sum, smul_smul, add_smul, Finset.sum_add_distrib]
  rw [add_comm]; congr 1; exact Finset.sum_congr rfl fun j _ => by rw [mul_comm (y 1)]

/-- `x ↦ ∑ⱼ x_{path i j} (j/3)`, the link of vertex `i` of copy `c` onto `Δ¹`. -/
def linkF (c : Fin n) (i : Fin 6) : E n →ₗ[ℝ] (Fin 2 →₀ ℝ) :=
  ∑ j, ((EuclideanSpace.proj (finProdFinEquiv (c, path i j)) : E n →L[ℝ] ℝ).toLinearMap).smulRight
    (q j)

lemma linkF_apply (c : Fin n) (i : Fin 6) (x : E n) :
    linkF c i x = ∑ j, crd x (c, path i j) • q j := by
  simp [linkF, crd]

lemma crd_pathsum (c : Fin n) (i : Fin 6) (a : Fin 4 → ℝ) (j : Fin 4) :
    crd (∑ k, a k • vtx n (c, path i k)) (c, path i j) = a j := by
  rw [crd_finsum, Finset.sum_eq_single j]
  · simp [crd_smul, crd_vtx]
  · intro k _ hk
    rw [crd_smul, crd_vtx, if_neg (fun h => hk ((path_injective i) (Prod.mk.inj h).2).symm),
      mul_zero]
  · simp

lemma crd_pathsum_of_not {c : Fin n} {i : Fin 6} (a : Fin 4 → ℝ) {dj : Fin n × Fin 6}
    (h : ∀ j, dj ≠ (c, path i j)) : crd (∑ k, a k • vtx n (c, path i k)) dj = 0 := by
  rw [crd_finsum]
  exact Finset.sum_eq_zero fun k _ => by rw [crd_smul, crd_vtx, if_neg (h k), mul_zero]

lemma linkF_pathsum (c : Fin n) (i : Fin 6) (a : Fin 4 → ℝ) :
    linkF c i (∑ k, a k • vtx n (c, path i k)) = ∑ j, a j • q j := by
  rw [linkF_apply]; simp only [crd_pathsum]

lemma edge_sub (i : Fin 6) (m : Fin 3) :
    ∀ j : Fin 4, j ≠ m.castSucc → j ≠ m.succ → path i j ∉
      ({path i m.castSucc, path i m.succ} : Finset (Fin 6)) := by
  intro j h1 h2 h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h
  exacts [h1 (path_injective i h), h2 (path_injective i h)]

lemma link_eq_pathsum {c : Fin n} {i : Fin 6} {x : E n} (m : Fin 3)
    (hz : ∀ j ∉ ({path i m.castSucc, path i m.succ} : Finset (Fin 6)).image (Prod.mk c),
      crd x j = 0) : x = ∑ k, crd x (c, path i k) • vtx n (c, path i k) := by
  apply crd_injective; funext dj
  by_cases h : ∃ j, dj = (c, path i j)
  · obtain ⟨j, rfl⟩ := h; rw [crd_pathsum]
  · push Not at h
    rw [crd_pathsum_of_not _ h]
    apply hz; intro hm
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    exacts [h _ rfl, h _ rfl]

end QT.Witnesses.AlgebraicTopology.TQFT.ModularFunctor.SliceValue

