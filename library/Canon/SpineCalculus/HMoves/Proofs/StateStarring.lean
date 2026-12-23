/-
Starring an edge of the state of weights.
-/
import Canon.Lemmas.SpineCalculus.Moves.CarryingSides
import Canon.Lemmas.SpineCalculus.Moves.EdgeRing
import Canon.Lemmas.SpineCalculus.Moves.Starring
import Canon.SpineCalculus.HMoves.Proofs.WeightsState

/-!
# Starring an edge of a state

The tetrahedra of a state of weights have four different vertices and are determined by them, so
the ring of tetrahedra around an edge has at least three members, with different third vertices.
If rings of this kind can be starred at the midpoints of their edges, a state has a starring
which is a state of the weights with the edge subdivided.

## Main results

* `SpineCalculus.LinkedTriangulation.IsStateOf.three_le_ringLength`
* `SpineCalculus.LinkedTriangulation.IsStateOf.injOn_ring`
* `SpineCalculus.LinkedTriangulation.IsStateOf.exists_stellar`
-/

noncomputable section

open Set Manifold3 TuraevViro Equiv SpineCalculus.EdgeStar

namespace SpineCalculus.LinkedTriangulation

variable {M : Type*} [TopologicalSpace M] {U : Type*} [DecidableEq U]
  {X : LinkedTriangulation M} {W : Weights M U}

/-- A point of one tetrahedron whose vertices are among those of another is a point of that
one, with the weights at its vertices for coordinates. -/
theorem exists_tetMap_eq_of_subset {t u : X.tri.Tet} {v w : Fin 4 → U}
    (hv : ∀ x a, W.weight (v a) (tetMap X.quasiRegular t x) = x.1 a)
    (hw : ∀ x a, W.weight (w a) (tetMap X.quasiRegular u x) = x.1 a) (x : stdSimplex ℝ (Fin 4))
    (h : (Finset.univ.filter fun a => 0 < x.1 a).image v ⊆ Finset.univ.image w) :
    ∃ y : stdSimplex ℝ (Fin 4), tetMap X.quasiRegular u y = tetMap X.quasiRegular t x ∧
      ∀ b, y.1 b = W.weight (w b) (tetMap X.quasiRegular t x) := by
  set q := tetMap X.quasiRegular t x
  have hsub : W.carrier q ⊆ Finset.univ.image w := carrier_tetMap hv x ▸ h
  refine ⟨⟨fun b => W.weight (w b) q, fun b => W.weight_nonneg _ q, ?_⟩,
    W.eq_of_weight _ _ fun z => ?_, fun _ => rfl⟩
  · rw [← Finset.sum_image (f := fun z => W.weight z q) fun a _ b _ e =>
      injective_of_weight_tetMap hw e]
    exact Weights.sum_eq_one hsub
  · by_cases hz : z ∈ Finset.univ.image w
    · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hz
      rw [hw]
    · rw [Weights.weight_eq_zero, Weights.weight_eq_zero fun hm => hz (hsub hm)]
      rw [carrier_tetMap hw]
      exact fun hm => hz (Finset.image_subset_image (Finset.filter_subset _ _) hm)

/-- A tetrahedron of a state is determined by its vertices. -/
theorem eq_of_image_subset {t u : X.tri.Tet} {v w : Fin 4 → U}
    (hv : ∀ x a, W.weight (v a) (tetMap X.quasiRegular t x) = x.1 a)
    (hw : ∀ x a, W.weight (w a) (tetMap X.quasiRegular u x) = x.1 a)
    (h : Finset.univ.image v ⊆ Finset.univ.image w) : t = u := by
  obtain ⟨y, hy, -⟩ := exists_tetMap_eq_of_subset hv hw stdSimplex.barycenter
    ((Finset.image_subset_image (Finset.filter_subset _ _)).trans h)
  exact (eq_of_tetMap_eq_of_forall_ne_zero X.quasiRegular (x := stdSimplex.barycenter)
    (renamePoint_barycenter_ne_zero 1) hy.symm).1

/-- A side of a state with the vertices of another side is that side or the one glued to it. -/
theorem eq_or_eq_otherSide_of_image {t u : X.tri.Tet} {v w : Fin 4 → U}
    (hv : ∀ x a, W.weight (v a) (tetMap X.quasiRegular t x) = x.1 a)
    (hw : ∀ x a, W.weight (w a) (tetMap X.quasiRegular u x) = x.1 a) {a b : Fin 4}
    (h : (Finset.univ.erase a).image v = (Finset.univ.erase b).image w) :
    (u, b) = (t, a) ∨ (u, b) = otherSide X.tri (t, a) := by
  have hz : ∀ c, (scalenePoint a).1 c = 0 ↔ c = a := scalenePoint_eq_zero_iff a
  have hfilter : (Finset.univ.filter fun c => 0 < (scalenePoint a).1 c) =
      Finset.univ.erase a := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    exact ⟨fun hc e => hc.ne' ((hz c).2 e),
      fun hc => ((scalenePoint a).2.1 c).lt_of_ne fun e => hc ((hz c).1 e.symm)⟩
  obtain ⟨y, hy, hyb⟩ := exists_tetMap_eq_of_subset hv hw (scalenePoint a)
    (hfilter ▸ h.subset.trans (Finset.image_subset_image (Finset.erase_subset _ _)))
  have hyb0 : y.1 b = 0 := by
    rw [hyb]
    refine Weights.weight_eq_zero ?_
    rw [carrier_tetMap hv, hfilter, h]
    intro hm
    obtain ⟨c, hc, e⟩ := Finset.mem_image.1 hm
    exact (Finset.mem_erase.1 hc).1 (injective_of_weight_tetMap hw e)
  rcases eq_or_of_tetrahedronMap_eq_of_side X.tri (t, a)
    (x := simplexPoint X.quasiRegular t (scalenePoint a)) hz hy.symm with ⟨rfl, e⟩ | ⟨rfl, e⟩
  · have e' := congrFun e b
    exact Or.inl (Prod.ext rfl ((hz b).1 (e'.symm.trans hyb0)))
  · have e' : (scalenePoint a).1 ((sideGluing X.tri (t, a)).symm b) = 0 :=
      (congrFun e b).symm.trans hyb0
    refine Or.inr (Prod.ext rfl ?_)
    exact ((Equiv.symm_apply_eq _).1 ((hz _).1 e')).trans (sideGluing_apex X.tri (t, a))

namespace IsStateOf

variable (hX : X.IsStateOf W) (φ : X.tri.Tet × Perm (Fin 4))

/-- The vertices of a flag of a state, in the order of the flag. -/
private def vert (ψ : X.tri.Tet × Perm (Fin 4)) (k : Fin 4) : U :=
  (hX ψ.1).choose (ψ.2 k)

omit [DecidableEq U] in
/-- The vertices of consecutive flags. -/
private theorem vert_flagNext {k : Fin 4} (hk : k ≠ 2) :
    vert hX (flagNext X.tri φ) (swap 2 3 k) = vert hX φ k := by
  have h := flagPoint_flagNext X.quasiRegular φ (x := ⟨Pi.single k 1, single_mem_stdSimplex ℝ k⟩)
    (Pi.single_eq_of_ne hk.symm _)
  rw [renamePoint_vertex, flagPoint, flagPoint, renamePoint_vertex, renamePoint_vertex] at h
  by_contra hne
  have h1 := (hX φ.1).choose_spec ⟨Pi.single (φ.2 k) 1, single_mem_stdSimplex ℝ _⟩ (φ.2 k)
  have h2 := (hX (flagNext X.tri φ).1).choose_spec
    ⟨Pi.single ((flagNext X.tri φ).2 (swap 2 3 k)) 1, single_mem_stdSimplex ℝ _⟩
    ((flagNext X.tri φ).2 (swap 2 3 k))
  simp only [Pi.single_eq_same] at h1 h2
  rw [← h] at h1
  set q := tetMap X.quasiRegular (flagNext X.tri φ).1 _
  have hs : ({vert hX φ k, vert hX (flagNext X.tri φ) (swap 2 3 k)} : Set U).Finite :=
    Set.toFinite _
  classical
  have hle : ∑ z ∈ ({vert hX φ k, vert hX (flagNext X.tri φ) (swap 2 3 k)} : Finset U),
      W.weight z q ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      fun z _ _ => W.weight_nonneg z q).trans
      (Weights.sum_eq_one (Finset.subset_union_right (s₂ := W.carrier q))).le
  rw [Finset.sum_pair (Ne.symm hne)] at hle
  exact absurd hle (by
    show ¬ W.weight (vert hX φ k) q + W.weight (vert hX (flagNext X.tri φ) (swap 2 3 k)) q ≤ 1
    rw [show W.weight (vert hX φ k) q = 1 from h1,
      show W.weight (vert hX (flagNext X.tri φ) (swap 2 3 k)) q = 1 from h2]
    norm_num)

omit [DecidableEq U] in
/-- All flags of a ring have the two ends in common. -/
private theorem vert_flagAt (i : ℕ) :
    vert hX (flagAt φ i) 0 = vert hX φ 0 ∧ vert hX (flagAt φ i) 1 = vert hX φ 1 ∧
      vert hX (flagAt φ (i + 1)) 2 = vert hX (flagAt φ i) 3 := by
  induction i with
  | zero =>
    exact ⟨rfl, rfl, by
      simpa [flagAt_succ] using vert_flagNext hX (flagAt φ 0) (k := 3) (by decide)⟩
  | succ i ih =>
    have h : ∀ (j : ℕ) (k : Fin 4), k ≠ 2 →
        vert hX (flagAt φ (j + 1)) (swap 2 3 k) = vert hX (flagAt φ j) k := fun j k hk => by
      rw [flagAt_succ]
      exact vert_flagNext hX _ hk
    exact ⟨(h i 0 (by decide)).trans ih.1, (h i 1 (by decide)).trans ih.2.1,
      by simpa using h (i + 1) 3 (by decide)⟩

/-- The vertices of the side opposite a vertex of a flag. -/
private theorem image_erase (ψ : X.tri.Tet × Perm (Fin 4)) (k : Fin 4) :
    (Finset.univ.erase (ψ.2 k)).image (hX ψ.1).choose =
      (Finset.univ.erase k).image (vert hX ψ) := by
  rw [show vert hX ψ = (hX ψ.1).choose ∘ ψ.2 from rfl, ← Finset.image_image,
    Finset.image_erase ψ.2.injective, Finset.image_univ_equiv]

include hX

/-- The third vertices of the flags of a ring are different points. -/
theorem injOn_ring :
    Set.InjOn (fun i => cornerPoint X.quasiRegular (flagAt φ i).1 ((flagAt φ i).2 2))
      (Set.Iio (ringLength φ)) := by
  intro i hi j hj hij
  have hv : vert hX (flagAt φ i) 2 = vert hX (flagAt φ j) 2 := by
    have h1 := (hX (flagAt φ i).1).choose_spec
      ⟨Pi.single ((flagAt φ i).2 2) 1, single_mem_stdSimplex ℝ _⟩ ((flagAt φ i).2 2)
    change W.weight (vert hX (flagAt φ i) 2) (cornerPoint _ _ _) = _ at h1
    simp only [Pi.single_eq_same] at h1
    rw [show cornerPoint _ _ _ = _ from hij] at h1
    have hm : vert hX (flagAt φ i) 2 ∈ W.carrier (tetMap X.quasiRegular (flagAt φ j).1
        ⟨Pi.single ((flagAt φ j).2 2) 1, single_mem_stdSimplex ℝ _⟩) :=
      W.mem_carrier.2 (h1.symm ▸ one_pos)
    rw [carrier_tetMap (hX (flagAt φ j).1).choose_spec] at hm
    obtain ⟨c, hc, hcv⟩ := Finset.mem_image.1 hm
    have hc' : c = (flagAt φ j).2 2 := by
      by_contra hne
      simp [hne] at hc
    rw [← hcv, hc']
    rfl
  have himg : (Finset.univ.erase ((flagAt φ i).2 3)).image (hX (flagAt φ i).1).choose =
      (Finset.univ.erase ((flagAt φ j).2 3)).image (hX (flagAt φ j).1).choose := by
    rw [image_erase hX, image_erase hX, show Finset.univ.erase (3 : Fin 4) = {0, 1, 2} from rfl]
    simp only [Finset.image_insert, Finset.image_singleton, (vert_flagAt hX φ i).1,
      (vert_flagAt hX φ i).2.1, (vert_flagAt hX φ j).1, (vert_flagAt hX φ j).2.1, hv]
  refine Nat.ModEq.eq_of_lt_of_lt ((flagAt_eq_iff φ).1 ?_) hi hj
  obtain h | h := eq_or_eq_otherSide_of_image (hX _).choose_spec (hX _).choose_spec himg
  · exact (flagAt_eq_of_tet_eq φ X.quasiRegular (Prod.ext_iff.1 h).1).symm
  · exfalso
    obtain ⟨k, hk⟩ := exists_flagAt_succ φ i
    have hside : ((flagAt φ i).1, (flagAt φ i).2 3) =
        otherSide X.tri ((flagAt φ k).1, (flagAt φ k).2 2) := by
      rw [← hk, flagAt_succ]
      refine Prod.ext rfl ?_
      simp [flagNext, ← sideGluing_apex]
    rw [hside, otherSide_otherSide] at h
    have he := flagAt_eq_of_tet_eq φ X.quasiRegular (Prod.ext_iff.1 h).1
    have h2 : (flagAt φ k).2 3 = (flagAt φ k).2 2 := by
      rw [← he]
      exact (congrArg Prod.snd h).trans (by rw [he])
    exact absurd ((flagAt φ k).2.injective h2) (by decide)

/-- A ring of a state has at least three tetrahedra. -/
theorem three_le_ringLength : 3 ≤ ringLength φ := by
  have hpos := period_pos φ
  by_contra hlt
  have h01 : flagAt φ 1 ≠ flagAt φ 0 := fun h =>
    otherSide_fst_ne X.quasiRegular (φ.1, φ.2 2) (Prod.ext_iff.1 h).1
  refine h01 (flagAt_eq_of_tet_eq φ X.quasiRegular ?_)
  have h2 : flagAt φ 2 = flagAt φ 0 := by
    refine (flagAt_eq_iff φ).2 ?_
    obtain h | h : ringLength φ = 1 ∨ ringLength φ = 2 := by omega
    all_goals
      rw [h]
      rfl
  refine eq_of_image_subset (hX _).choose_spec (hX _).choose_spec ?_
  have himg : ∀ ψ : X.tri.Tet × Perm (Fin 4),
      Finset.univ.image (hX ψ.1).choose = Finset.univ.image (vert hX ψ) := fun ψ => by
    rw [show vert hX ψ = (hX ψ.1).choose ∘ ψ.2 from rfl, ← Finset.image_image,
      Finset.image_univ_equiv]
  rw [himg, himg, Finset.image_subset_iff]
  intro c _
  have h3 : vert hX (flagAt φ 0) 2 = vert hX (flagAt φ 1) 3 := by
    rw [← h2]
    exact (vert_flagAt hX φ 1).2.2
  fin_cases c
  · exact Finset.mem_image.2 ⟨0, Finset.mem_univ _, ((vert_flagAt hX φ 1).1.trans rfl).symm⟩
  · exact Finset.mem_image.2 ⟨1, Finset.mem_univ _, ((vert_flagAt hX φ 1).2.1.trans rfl).symm⟩
  · exact Finset.mem_image.2 ⟨3, Finset.mem_univ _, (vert_flagAt hX φ 0).2.2.symm⟩
  · exact Finset.mem_image.2 ⟨2, Finset.mem_univ _, h3⟩

end IsStateOf

/-- Weights at the cone over a side from the midpoint of an edge with an end opposite the side. -/
private theorem stellarWeight_cone {a w c : U} (haw : a ≠ w) (hca : c ≠ a) (hcw : c ≠ w)
    (hc : {c} ∉ W.faces) {v : Fin 4 → U} (hvi : Function.Injective v) {i j : Fin 4}
    (hij : i ≠ j) (hia : v i = a ∧ v j = w ∨ v i = w ∧ v j = a) (hvc : ∀ b, v b ≠ c)
    {x : Fin 4 → ℝ} (hx : ∀ b, 0 ≤ x b) {q : M}
    (hq : ∀ b, W.weight (v b) q =
      (if b = i then x i / 2 else if b = j then x j + x i / 2 else x b)) (b : Fin 4) :
    W.stellarWeight a w c (if b = i then c else v b) q = x b := by
  have hi := hq i
  have hj := hq j
  rw [if_pos rfl] at hi
  rw [if_neg hij.symm, if_pos rfl] at hj
  have hm : W.stellarMass a w q = x i / 2 := by
    rcases hia with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [Weights.stellarMass, hi, hj, min_eq_left (by linarith [hx j])]
    · rw [Weights.stellarMass, hi, hj, min_eq_right (by linarith [hx j])]
  by_cases hbi : b = i
  · subst hbi
    rw [if_pos rfl, Weights.stellarWeight_self hca hcw hc, hm]
    ring
  rw [if_neg hbi, Weights.stellarWeight, hm, hq, if_neg hbi, Weights.stellarShift,
    if_neg (hvc b)]
  by_cases hbj : b = j
  · subst hbj
    rcases hia with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [if_pos rfl, if_neg (hvi.ne hbi), if_pos rfl]
      ring
    · rw [if_pos rfl, if_pos rfl, if_neg (hvi.ne hbi)]
      ring
  · rcases hia with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals
      rw [if_neg hbj, if_neg (hvi.ne ‹_›), if_neg (hvi.ne ‹_›)]
      ring

/-- **Starring an edge of a state.** If every edge with a ring of three or more tetrahedra with
different third vertices can be starred by steps, the midpoint of an edge of a state can, and
the result is a state of the weights with the edge subdivided. -/
theorem IsStateOf.exists_stellar {r : LinkedTriangulation M → LinkedTriangulation M → Prop}
    (hstar : ∀ (X : LinkedTriangulation M) (φ : X.tri.Tet × Perm (Fin 4))
      (y : stdSimplex ℝ (Fin 4)), y.1 2 = 0 → y.1 3 = 0 → 0 < y.1 0 → 0 < y.1 1 →
      3 ≤ ringLength φ →
      Set.InjOn (fun i => cornerPoint X.quasiRegular (flagAt φ i).1 ((flagAt φ i).2 2))
        (Set.Iio (ringLength φ)) →
      ∃ Y, Relation.EqvGen r X Y ∧ X.IsStarring (flagPoint X.quasiRegular φ y) Y)
    (hX : X.IsStateOf W) {a w c : U} (haw : a ≠ w) (hca : c ≠ a) (hcw : c ≠ w)
    (he : {a, w} ∈ W.faces) (hc : {c} ∉ W.faces) :
    ∃ Y, Relation.EqvGen r X Y ∧ Y.carrier = X.carrier ∧
      Y.IsStateOf (W.stellar haw hca hcw he hc) := by
  obtain ⟨p, hp⟩ : ∃ p, ∀ u, W.weight u p =
      (↑({a, w} : Finset U) : Set U).indicator (fun _ => (1 / 2 : ℝ)) u :=
    W.exists_point _ he (fun _ => 1 / 2) (fun _ _ => by norm_num)
      (by rw [Finset.sum_pair haw]; norm_num)
  have hpa : W.weight a p = 1 / 2 := by simp [hp]
  have hpw : W.weight w p = 1 / 2 := by simp [hp]
  obtain ⟨z, y₀, hy₀⟩ := exists_tetMap_eq X.quasiRegular p
  obtain ⟨v, hv⟩ := hX z
  have hmem : ∀ u, u ∈ ({a, w} : Finset U) → ∃ b, v b = u := fun u hu => by
    have : u ∈ W.carrier (tetMap X.quasiRegular z y₀) := by
      rw [hy₀, W.mem_carrier, hp, indicator_of_mem (Finset.mem_coe.2 hu)]
      norm_num
    rw [carrier_tetMap hv] at this
    obtain ⟨b, -, hb⟩ := Finset.mem_image.1 this
    exact ⟨b, hb⟩
  obtain ⟨i, hi⟩ := hmem a (by simp)
  obtain ⟨j, hj⟩ := hmem w (by simp)
  have hij : i ≠ j := fun h => haw (by rw [← hi, ← hj, h])
  obtain ⟨π, h0, h1⟩ : ∃ π : Perm (Fin 4), π 0 = i ∧ π 1 = j := by
    clear hi hj
    revert i j
    decide
  let y : stdSimplex ℝ (Fin 4) :=
    ⟨![1 / 2, 1 / 2, 0, 0], fun b => by fin_cases b <;> simp, by simp [Fin.sum_univ_four]; norm_num⟩
  obtain ⟨Y, hXY, hc', hpieces⟩ := hstar X (z, π) y rfl rfl (by simp [y]) (by simp [y])
    (hX.three_le_ringLength _) (hX.injOn_ring _)
  have hflag : flagPoint X.quasiRegular (z, π) y = p := by
    rw [flagPoint]
    refine Eq.trans ?_ hy₀
    refine congrArg (tetMap X.quasiRegular z) (Subtype.ext (funext fun b => ?_))
    rw [← hv y₀ b, hy₀, hp]
    show y.1 (π.symm b) = _
    obtain ⟨k, rfl⟩ := π.surjective b
    rw [Equiv.symm_apply_apply]
    have hk : π k ≠ i → π k ≠ j → v (π k) ∉ ({a, w} : Finset U) := fun h h' hm => by
      rcases Finset.mem_insert.1 hm with e | e
      · exact h (injective_of_weight_tetMap hv (e.trans hi.symm))
      · exact h' (injective_of_weight_tetMap hv ((Finset.mem_singleton.1 e).trans hj.symm))
    obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
      fin_cases k <;> simp
    · show y.1 0 = _
      rw [h0, hi]; simp [y]
    · show y.1 1 = _
      rw [h1, hj]; simp [y]
    all_goals
      rw [indicator_of_notMem (mt Finset.mem_coe.1 (hk
        (h0 ▸ π.injective.ne (by decide)) (h1 ▸ π.injective.ne (by decide))))]
      rfl
  rw [hflag] at hpieces
  refine ⟨Y, hXY, hc', fun z' => ?_⟩
  obtain ⟨φ, ⟨t, ht⟩, ρ, hρ⟩ := hpieces z'
  obtain ⟨v', hv'⟩ := hX t
  rcases ht with ⟨rfl, hno⟩ | ⟨y', k, hy', hk, rfl⟩
  · refine ⟨fun b => v' (ρ b), fun x b => ?_⟩
    rw [hρ]
    show W.stellarWeight a w c (v' (ρ b)) _ = _
    have hm : W.stellarMass a w (tetMap X.quasiRegular t (renamePoint ρ x)) = 0 := by
      refine (Weights.stellarMass_cases a w _).resolve_right fun ⟨ha, hw'⟩ => ?_
      rw [carrier_tetMap hv'] at ha hw'
      have hsub : (Finset.univ.filter fun b => 0 < y₀.1 b).image v ⊆ Finset.univ.image v' := by
        rw [← carrier_tetMap hv, hy₀]
        intro u hu
        rw [W.mem_carrier, hp] at hu
        have hu' : u = a ∨ u = w := by
          by_contra hn
          rw [indicator_of_notMem (by simpa using hn)] at hu
          exact lt_irrefl _ hu
        rcases hu' with rfl | rfl
        exacts [Finset.image_subset_image (Finset.filter_subset _ _) ha,
          Finset.image_subset_image (Finset.filter_subset _ _) hw']
      obtain ⟨y', hy', -⟩ := exists_tetMap_eq_of_subset hv hv' y₀ hsub
      exact hno y' (hy'.trans hy₀)
    rw [Weights.stellarWeight, hm, zero_mul, add_zero, hv']
    exact congrArg x.1 (ρ.symm_apply_apply b)
  · have hy'v : ∀ b, y'.1 b = if v' b = a ∨ v' b = w then 1 / 2 else 0 := fun b => by
      rw [← hv' y' b, hy', hp]
      by_cases h : v' b = a ∨ v' b = w
      · rw [if_pos h, indicator_of_mem (by simpa using h)]
      · rw [if_neg h, indicator_of_notMem (by simpa using h)]
    have hva : ∀ u, u ∈ ({a, w} : Finset U) → ∃ b, v' b = u := fun u hu => by
      have : u ∈ W.carrier (tetMap X.quasiRegular t y') := by
        rw [hy', W.mem_carrier, hp, indicator_of_mem (Finset.mem_coe.2 hu)]
        norm_num
      rw [carrier_tetMap hv'] at this
      obtain ⟨b, -, hb⟩ := Finset.mem_image.1 this
      exact ⟨b, hb⟩
    obtain ⟨l, hl, hkl⟩ : ∃ l, k ≠ l ∧ (v' k = a ∧ v' l = w ∨ v' k = w ∧ v' l = a) := by
      have hkaw : v' k = a ∨ v' k = w := by
        by_contra hn
        exact hk ((hy'v k).trans (if_neg hn))
      rcases hkaw with hka | hkw
      · obtain ⟨l, hl⟩ := hva w (by simp)
        exact ⟨l, fun h => haw (by rw [← hka, h, hl]), Or.inl ⟨hka, hl⟩⟩
      · obtain ⟨l, hl⟩ := hva a (by simp)
        exact ⟨l, fun h => haw (by rw [← hl, ← h, hkw]), Or.inr ⟨hkw, hl⟩⟩
    have hvi := injective_of_weight_tetMap hv'
    have hvc : ∀ b, v' b ≠ c := fun b h => by
      have := hv' stdSimplex.barycenter b
      rw [h, Weights.weight_eq_zero_of_notMem_faces hc] at this
      exact (show (0 : ℝ) ≠ 1 / 4 by norm_num) (this.trans (barycenter_four b))
    refine ⟨fun b => if ρ b = k then c else v' (ρ b), fun x b => ?_⟩
    rw [hρ]
    show W.stellarWeight a w c _ _ = _
    rw [Function.comp_apply]
    refine (stellarWeight_cone haw hca hcw hc hvi hl hkl hvc (renamePoint ρ x).2.1
      (fun d => ?_) (ρ b)).trans (congrArg x.1 (ρ.symm_apply_apply b))
    rw [hv']
    show (if d = k then 0 else (renamePoint ρ x).1 d) + (renamePoint ρ x).1 k * y'.1 d = _
    rw [hy'v]
    have hd : (v' d = a ∨ v' d = w) ↔ d = k ∨ d = l := by
      rcases hkl with ⟨ha, hb⟩ | ⟨ha, hb⟩
      all_goals
        rw [← ha, ← hb, hvi.eq_iff, hvi.eq_iff]
      exact Or.comm
    by_cases h1' : d = k
    · subst h1'
      rw [if_pos rfl, if_pos (hd.2 (Or.inl rfl)), if_pos rfl]
      ring
    · rw [if_neg h1', if_neg h1']
      by_cases h2' : d = l
      · rw [if_pos (hd.2 (Or.inr h2')), if_pos h2', h2']
        ring
      · rw [if_neg (hd.not.2 (not_or.2 ⟨h1', h2'⟩)), if_neg h2']
        ring

end SpineCalculus.LinkedTriangulation

end
