import Canon.Lemmas.StatementNotions.OneBall.Affine
import Canon.Lemmas.StatementNotions.OneBall.Contraction
import Canon.Lemmas.StatementNotions.OneBall.Ends
import Canon.Lemmas.StatementNotions.OneBall.Maps
import Canon.StatementNotions.OneBall
import Canon.StatementNotions.PLManifold.Sanity

/-!
# Tests for oriented intervals and families of embeddings

* The category of intervals is equivalent to the one of all `1`-balls with an orientation; an
  interval starts at its lower end.  A ball has two orientations and need not be straight; it cannot
  be turned round; a circle is no ball.
* A homeomorphism of `1`-balls without an orientation is a morphism for one orientation of its
  target; some homeomorphism exchanges the two orientations of a ball.
* Any two intervals are isomorphic; a homeomorphism of the unit interval need not be affine, but is
  piecewise linear and preserves the ends.
* The vertices of the simplicial monoid of embeddings are the homeomorphisms of the unit interval to
  an interval in it, and they are multiplied by composition.  They are limits of homeomorphisms of
  the unit interval that expand thin collars of the ends.
* If both ends are fixed, the simplices are the piecewise-linear families of homeomorphisms.
* The simplicial monoid contracts to the identity.  Scaling is no edge of it: the values are not
  piecewise linear in the parameter and the point together.
-/

noncomputable section

namespace PLBlob.OneBallSanity

open CategoryTheory Set Opposite Simplicial

/-- Homeomorphisms preserve the first end. -/
theorem map_zero (f : OneBall.unit ⟶ .unit) (x : Icc (0 : ℝ) 1) (hx : (x : ℝ) = 0) :
    (f.1 x : ℝ) = 0 := by
  obtain rfl : x = OneBall.unit.first := Subtype.ext hx
  exact congrArg Subtype.val (OneBall.map_first f)

/-- The interval marked at the first end and the interval marked at the last end are not isomorphic:
homeomorphisms do not interchange the ends. -/
theorem not_exists_map_zero_eq_one :
    ¬ ∃ f : OneBall.unit ⟶ .unit, (f.1 (0 : Icc (0 : ℝ) 1) : ℝ) = 1 :=
  fun ⟨f, hf⟩ => zero_ne_one ((map_zero f 0 rfl).symm.trans hf)

/-- Every morphism is an isomorphism. -/
theorem isIso {J J' : OneBall} (f : J ⟶ J') : IsIso f := OneBall.isIso f

/-- Any two intervals are isomorphic. -/
theorem nonempty_iso (J J' : OneBall) : Nonempty (J ≅ J') :=
  have ⟨f⟩ := OneBall.nonempty_hom J J'
  ⟨@asIso _ _ _ _ f (isIso f)⟩

/-- Homeomorphisms need not be affine. -/
theorem exists_not_affine : ∃ f : OneBall.unit ⟶ .unit,
    ¬ ∃ a : ℝ →ᵃ[ℝ] ℝ, ∀ x : Icc (0 : ℝ) 1, (f.1 x : ℝ) = a x := by
  obtain ⟨f, hf⟩ := OneBall.exists_map_half
  refine ⟨f, fun ⟨a, ha⟩ => ?_⟩
  have h0 : a 0 = 0 := (ha 0).symm.trans (map_zero f 0 rfl)
  have h1 : a 1 = 1 := (ha 1).symm.trans (congrArg Subtype.val (OneBall.map_last f))
  have h2 : a (1 / 2) = 1 / 3 :=
    (ha ⟨1 / 2, by norm_num, by norm_num⟩).symm.trans (hf ⟨1 / 2, by norm_num, by norm_num⟩ rfl)
  have h3 := a.apply_lineMap 0 1 (1 / 2)
  rw [h0, h1] at h3
  norm_num [AffineMap.lineMap_apply] at h3 h2
  linarith

/-- Three points of a parabola do not lie on a line. -/
theorem eq_of_sq_eq {a : ℝ →ᵃ[ℝ] ℝ} {x y z : ℝ} (hx : x * x = a x) (hy : y * y = a y)
    (hz : z * z = a z) (hxy : x ≠ y) (hxz : x ≠ z) : y = z := by
  have h (t : ℝ) : a t = t * a.linear 1 + a 0 := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    exact congrFun a.decomp t
  rw [h] at hx hy hz
  have h1 : x + y = a.linear 1 :=
    mul_left_cancel₀ (sub_ne_zero.2 hxy) (by linear_combination hx - hy)
  have h2 : x + z = a.linear 1 :=
    mul_left_cancel₀ (sub_ne_zero.2 hxz) (by linear_combination hx - hz)
  linarith

/-- Squaring is not a selection among finitely many affine maps. -/
theorem not_forall_exists_sq (A : Finset (ℝ →ᵃ[ℝ] ℝ)) :
    ¬ ∀ x ∈ Icc (0 : ℝ) 1, ∃ a ∈ A, x * x = a x := by
  intro hA
  choose a ha haf using fun x : Icc (0 : ℝ) 1 => hA x x.2
  have : Infinite (Icc (0 : ℝ) 1) := (Icc_infinite zero_lt_one).to_subtype
  obtain ⟨c, hc⟩ := Finite.exists_infinite_fiber fun x : Icc (0 : ℝ) 1 => (⟨a x, ha x⟩ : A)
  let e := Infinite.natEmbedding ((fun x : Icc (0 : ℝ) 1 => (⟨a x, ha x⟩ : A)) ⁻¹' {c})
  have he (n : ℕ) : ((e n).1 : ℝ) * (e n).1 = c.1 (e n).1 := by
    rw [haf, show a (e n).1 = c.1 from congrArg Subtype.val (e n).2]
  have hne {m n : ℕ} (h : ((e m).1 : ℝ) = (e n).1) : m = n :=
    e.injective (Subtype.ext (Subtype.ext h))
  exact absurd (hne (eq_of_sq_eq (he 0) (he 1) (he 2) (fun h => absurd (hne h) zero_ne_one)
    fun h => absurd (hne h) (by norm_num))) (by norm_num)

/-- Squaring is not piecewise linear. -/
theorem not_exists_sq : ¬ ∃ f : OneBall.unit ⟶ .unit,
    ∀ x : Icc (0 : ℝ) 1, (f.1 x : ℝ) = x * x := by
  rintro ⟨f, hf⟩
  obtain ⟨A, hA⟩ := f.1.isPL.exists_finset isCompact_Icc
  exact not_forall_exists_sq A fun x hx =>
    (hA ⟨x, hx⟩).imp fun a h => ⟨h.1, (hf ⟨x, hx⟩).symm.trans h.2⟩

section Arcs

open FurtherNotions

/-- The intervals represent all piecewise-linear `1`-balls with an orientation: the category that
they form is equivalent to the one of all of these. -/
theorem exists_isEquivalence : ∃ F : OneBall ⥤ OrientedArc, F.IsEquivalence ∧
    ∀ J, F.obj J = .interval J.2 :=
  ⟨Interval.toOrientedArc, inferInstance, fun _ => rfl⟩

/-- An interval, read as an oriented arc, starts at its lower end. -/
theorem toOrientedArc_start (J : OneBall) :
    (Interval.toOrientedArc.obj J).start.1 = fun _ : Fin 1 => J.1.fst := rfl

/-- A `1`-ball of any shape is homeomorphic to every interval, from either of its ends. -/
theorem exists_homeo {X : Manifold 1} (h : X.IsBall) (x : X.boundary) (J : OneBall) :
    ∃ e : PLHomeo J.carrier X.carrier, e J.first = X.incl x := by
  obtain ⟨f⟩ := OrientedArc.nonempty_hom_interval ⟨⟨X, h⟩, x⟩
  obtain ⟨g⟩ := OneBall.nonempty_hom J .unit
  refine ⟨(g.1.trans OneBall.unit.coordHomeo).trans f.1.symm, ?_⟩
  have h1 : f.1 (X.incl x) = OneBall.unit.coordHomeo OneBall.unit.first := f.2
  exact (congrArg (fun t => f.1.symm (OneBall.unit.coordHomeo t)) (OneBall.map_first g)).trans
    ((congrArg f.1.symm h1.symm).trans (f.1.symm_apply_apply _))

/-- A `1`-ball has exactly two orientations. -/
theorem card_boundary {X : Manifold 1} (h : X.IsBall) : Nat.card X.boundary = 2 := by
  obtain ⟨e⟩ := h
  have e : X.Homeo (cubeManifold 1) := e
  have h : boundarySet 1 (cube 1) = {fun _ => 0, fun _ => 1} := by
    ext x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨i, hi⟩ :=
        (mem_boundarySet_Icc_iff (fun _ => zero_lt_one) (boundarySet_subset _ hx)).1 hx
      exact hi.imp (fun h => funext fun j => Subsingleton.elim i j ▸ h)
        fun h => funext fun j => Subsingleton.elim i j ▸ h
    · rcases hx with rfl | rfl
      · exact PLManifoldSanity.start.2
      · exact PLManifoldSanity.finish.2
  exact (Nat.card_congr e.boundary.toEquiv).trans ((congrArg ncard h).trans
    (ncard_pair fun h => zero_ne_one (congrFun h (0 : Fin 1))))

/-- **Balls without an orientation**: every homeomorphism of `1`-balls is a morphism for exactly one
orientation of its target, so that the orientations alone tell this category from theirs. -/
theorem existsUnique_hom_eq {X Y : {X : Manifold 1 // X.IsBall}} (e : X.1.Homeo Y.1)
    (x : X.1.boundary) :
    ∃! y : Y.1.boundary, ∃ f : Quiver.Hom (V := OrientedArc) ⟨X, x⟩ ⟨Y, y⟩, f.1 = e := by
  refine ⟨e.boundary x, ⟨⟨e, (Manifold.incl_boundary e x).symm⟩, rfl⟩, ?_⟩
  rintro y ⟨f, rfl⟩
  exact Y.1.incl_injective (f.2.symm.trans (Manifold.incl_boundary f.1 x).symm)

/-- Some homeomorphism turns a `1`-ball round, and is a morphism to the other orientation. -/
theorem nonempty_hom_reverse (X : {X : Manifold 1 // X.IsBall}) (x x' : X.1.boundary) :
    Nonempty (Quiver.Hom (V := OrientedArc) ⟨X, x⟩ ⟨X, x'⟩) := by
  obtain ⟨f⟩ := OrientedArc.nonempty_hom_interval ⟨X, x⟩
  obtain ⟨g⟩ := OrientedArc.nonempty_hom_interval ⟨X, x'⟩
  have := OrientedArc.isIso g
  exact ⟨f ≫ inv g⟩

/-- A `1`-ball need not be straight: an arc that is isomorphic to an interval can be bent. -/
theorem exists_not_convex : ∃ (J : OneBall) (X : OrientedArc),
    Nonempty (Interval.toOrientedArc.obj J ≅ X) ∧ ¬Convex ℝ X.toManifold.carrier := by
  obtain ⟨X, hX, h⟩ := PLManifoldSanity.exists_isBall_not_convex
  have : Nonempty X.boundary := (Nat.card_pos_iff.1 ((card_boundary hX).symm ▸ two_pos)).1
  obtain ⟨J, hJ⟩ := Functor.EssSurj.mem_essImage (F := Interval.toOrientedArc)
    ⟨⟨X, hX⟩, Classical.arbitrary _⟩
  exact ⟨J, _, hJ, h⟩

/-- The boundary of a surface is no `1`-ball: it has no ends. -/
theorem isEmpty_plHomeo_boundary (J : OneBall) (Y : Manifold 2) :
    IsEmpty (PLHomeo J.carrier Y.boundary.carrier) := by
  refine ⟨fun e => (PLManifoldSanity.isEmpty_boundary_boundary Y).false ?_⟩
  have e' : (Interval.toOrientedArc.obj J).toManifold.Homeo Y.boundary := J.coordHomeo.symm.trans e
  exact e'.boundary (Interval.toOrientedArc.obj J).2

/-- The identity is the only involution: a `1`-ball cannot be turned round. -/
theorem eq_id_of_comp_eq_id {J : OneBall} (f : J ⟶ J) (h : f ≫ f = 𝟙 J) : f = 𝟙 J := by
  refine OneBall.hom_ext fun x => ?_
  have h2 : f.1 (f.1 x) = x := congr($(congrArg Subtype.val h) x)
  rcases le_total (f.1 x) x with hx | hx
  · exact hx.antisymm (h2.symm.trans_le (f.2 hx))
  · exact ((f.2 hx).trans_eq h2).antisymm hx

end Arcs

section Embeddings

variable {T : Set (Icc (0 : ℝ) 1)}

/-- Simplices are multiplied by composition. -/
theorem mul_apply {n : ℕ} (F G : (embeddings T) _⦋n⦌) (p) (x : Icc (0 : ℝ) 1) :
    (F * G).1 p x = F.1 p (G.1 p x) := rfl

/-- The members of a simplex are piecewise linear. -/
theorem isPL_apply {n : ℕ} (F : (embeddings T) _⦋n⦌) (p) : IsPL (F.1 p) :=
  IsPL.comp (g := fun z : (stdSimplex ℝ (Fin (n + 1)) ×ˢ Icc (0 : ℝ) 1 :
    Set ((Fin (n + 1) → ℝ) × ℝ)) => F.1 ⟨z.1.1, z.2.1⟩ ⟨z.1.2, z.2.2⟩) F.2.1
      (IsPL.prodMk (f := fun _ => p) (isPL_of_affine continuous_const (AffineMap.const ℝ ℝ p.1)
        fun _ => rfl) isPL_id)

/-- The members of a simplex are homeomorphisms to an interval in the unit interval. -/
theorem exists_eq_hom {n : ℕ} (F : (embeddings T) _⦋n⦌) (p) :
    ∃ (a b : ℝ) (hab : a < b) (f : OneBall.unit ⟶ .mk hab), 0 ≤ a ∧ b ≤ 1 ∧
      ∀ x : Icc (0 : ℝ) 1, (F.1 p x : ℝ) = f.1 x := by
  have hm : StrictMono (F.1 p) := F.2.2.1 p
  let G : Icc (0 : ℝ) 1 → Icc (F.1 p 0 : ℝ) (F.1 p 1) := fun x =>
    ⟨F.1 p x, hm.monotone x.2.1, hm.monotone x.2.2⟩
  obtain ⟨g, hg⟩ := OneBall.exists_hom zero_lt_one (hm zero_lt_one) G
    ((isPL_iff_val fun _ => rfl).1 (isPL_apply F p)) (fun _ _ h => hm h) rfl rfl
  exact ⟨_, _, hm zero_lt_one, g, (F.1 p 0).2.1, (F.1 p 1).2.2,
    fun x => (congrArg Subtype.val (hg x)).symm⟩

/-- A homeomorphism to an interval in the unit interval is a vertex. -/
theorem exists_vertex {a b : ℝ} (hab : a < b) (ha : 0 ≤ a) (hb : b ≤ 1)
    (f : OneBall.unit ⟶ .mk hab) : ∃ φ : (embeddings ∅) _⦋0⦌, ∀ p (x : Icc (0 : ℝ) 1),
      (φ.1 p x : ℝ) = f.1 x :=
  exists_embedding hab ha hb f fun _ h => h.elim

/-- Every embedding is a limit of homeomorphisms that expand thin collars of the ends. -/
theorem exists_hom_eq {n : ℕ} (F : (embeddings T) _⦋n⦌) (p) {e : ℝ} (he : 0 < e) (he' : e ≤ 1) :
    ∃ h : OneBall.unit ⟶ .unit, ∀ x : Icc (0 : ℝ) 1, e ≤ x → x ≤ 1 - e → h.1 x = F.1 p x := by
  obtain ⟨f, hf⟩ : ∃ f : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1, f = F.1 p := ⟨_, rfl⟩
  have hF : IsPL f := hf ▸ isPL_apply F p
  have hm : StrictMono f := hf ▸ F.2.2.1 p
  have hc := hF.continuous
  let a (x : Icc (0 : ℝ) 1) : (univ : Set ℝ) := ⟨x / e, mem_univ _⟩
  let b (x : Icc (0 : ℝ) 1) : (univ : Set ℝ) := ⟨1 - (1 - x) / e, mem_univ _⟩
  let c (x : Icc (0 : ℝ) 1) : (univ : Set ℝ) := ⟨min (f x : ℝ) (x / e), mem_univ _⟩
  have ha : IsPL a := isPL_of_affine (by fun_prop) (e⁻¹ • AffineMap.id ℝ ℝ) fun x => by
    simp [a, div_eq_inv_mul]
  have hb : IsPL b := isPL_of_affine (by fun_prop)
    (AffineMap.const ℝ ℝ 1 - e⁻¹ • (AffineMap.const ℝ ℝ 1 - AffineMap.id ℝ ℝ)) fun x => by
      simp [b, div_eq_inv_mul]
  obtain ⟨h, hh⟩ := OneBall.exists_hom zero_lt_one zero_lt_one (fun x =>
    ⟨max (min (f x : ℝ) (x / e)) (1 - (1 - x) / e),
      le_max_of_le_left (le_min (f x).2.1 (div_nonneg x.2.1 he.le)),
      max_le (min_le_of_left_le (f x).2.2)
        (sub_le_self _ (div_nonneg (sub_nonneg.2 x.2.2) he.le))⟩)
    (.of_eq_or (.of_eq_or hF ha (h := c) (by fun_prop) fun _ => min_choice _ _) hb (by fun_prop)
      fun _ => max_choice _ _)
    (fun x y (hxy : (x : ℝ) < y) => max_lt_max
      (min_lt_min (show (f x : ℝ) < f y from hm hxy) (div_lt_div_of_pos_right hxy he))
      (sub_lt_sub_left (div_lt_div_of_pos_right (sub_lt_sub_left hxy 1) he) 1))
    (show max (min (f 0 : ℝ) (0 / e)) (1 - (1 - 0) / e) = 0 by
      rw [zero_div, min_eq_right (f 0).2.1, sub_zero,
        max_eq_left (sub_nonpos.2 (one_le_one_div he he'))])
    (show max (min (f 1 : ℝ) (1 / e)) (1 - (1 - 1) / e) = 1 by
      rw [sub_self, zero_div, sub_zero, max_eq_right (min_le_of_left_le (f 1).2.2)])
  refine ⟨h, fun x hx hx' => (hh x).trans (Subtype.ext ?_)⟩
  have h1 : 1 ≤ x / e := (one_le_div he).2 hx
  have h2 : 1 ≤ (1 - x) / e := (one_le_div he).2 (by linarith)
  rw [← hf]
  exact (congrArg (max · _) (min_eq_left ((f x).2.2.trans h1))).trans
    (max_eq_left ((sub_nonpos.2 h2).trans (f x).2.1))

/-- Only the identity fixes all points. -/
theorem subsingleton_univ (n : ℕ) : Subsingleton ((embeddings univ) _⦋n⦌) :=
  ⟨fun F G => Subtype.ext <| funext fun p => funext fun x =>
    (F.2.2.2 p x (mem_univ x)).trans (G.2.2.2 p x (mem_univ x)).symm⟩

/-- Scaling the interval is a family of embeddings, but the value at the parameter `p` and the point
`x` is not piecewise linear in `p` and `x` together, so it is no edge. -/
theorem not_exists_scaling : ¬ ∃ F : (embeddings ∅) _⦋1⦌,
    ∀ (p : stdSimplex ℝ (Fin 2)) (x : Icc (0 : ℝ) 1), (F.1 p x : ℝ) = (1 + p 1) / 2 * x := by
  classical
  rintro ⟨F, hF⟩
  let d : Icc (0 : ℝ) 1 → stdSimplex ℝ (Fin 2) := fun t =>
    ⟨![1 - t, t], fun i => by fin_cases i <;> simp [t.2.1, t.2.2], by simp⟩
  have hd : IsPL d := isPL_of_affine (by fun_prop)
    (AffineMap.pi ![AffineMap.const ℝ ℝ 1 - AffineMap.id ℝ ℝ, AffineMap.id ℝ ℝ]) fun t => by
      ext i; fin_cases i <;> simp [d]
  have h : IsPL fun t : Icc (0 : ℝ) 1 => F.1 (d t) t := IsPL.comp (g := fun z :
    (stdSimplex ℝ (Fin 2) ×ˢ Icc (0 : ℝ) 1 : Set ((Fin 2 → ℝ) × ℝ)) =>
      F.1 ⟨z.1.1, z.2.1⟩ ⟨z.1.2, z.2.2⟩) F.2.1 (hd.prodMk isPL_id)
  obtain ⟨A, hA⟩ := h.exists_finset isCompact_Icc
  refine not_forall_exists_sq (A.image fun a => (2 : ℝ) • a - AffineMap.id ℝ ℝ) fun x hx => ?_
  obtain ⟨a, ha, h⟩ := hA ⟨x, hx⟩
  refine ⟨_, Finset.mem_image_of_mem _ ha, ?_⟩
  have h' : (1 + x) / 2 * x = a x := (hF (d ⟨x, hx⟩) ⟨x, hx⟩).symm.trans h
  simp
  linarith

/-- If both ends are fixed, the simplices are the piecewise-linear families of homeomorphisms. -/
theorem exists_equiv (n : ℕ) :
    ∃ e : {f : stdSimplex ℝ (Fin (n + 1)) → (Icc (0 : ℝ) 1 ≃ₜ Icc (0 : ℝ) 1) //
        IsPLFamily (fun p => f p) ∧ ∀ p, f p 0 = 0 ∧ f p 1 = 1} ≃ (embeddings {0, 1}) _⦋n⦌,
      ∀ f p (x : Icc (0 : ℝ) 1), (e f).1 p x = f.1 p x := by
  refine ⟨.ofBijective (fun f => ⟨fun p x => f.1 p x, f.2.1, fun p => ?_, fun p x hx => ?_⟩)
    ⟨fun f g h => ?_, fun F => ?_⟩, fun _ _ _ => rfl⟩
  · have h : f.1 p 0 < f.1 p 1 := by
      rw [(f.2.2 p).1, (f.2.2 p).2]
      exact zero_lt_one
    exact (f.1 p).continuous.strictMono_of_inj_boundedOrder h.le (f.1 p).injective
  · rcases hx with rfl | rfl
    exacts [(f.2.2 p).1, (f.2.2 p).2]
  · exact Subtype.ext <| funext fun p => Homeomorph.ext fun x =>
      congrFun (congrFun (congrArg Subtype.val h) p) x
  · have hF (p) : Function.Surjective (F.1 p) := fun y =>
      mem_range_of_exists_le_of_exists_ge (isPL_apply F p).continuous
        ⟨0, (F.2.2.2 p 0 (mem_insert _ _)).trans_le y.2.1⟩
        ⟨1, (show y ≤ 1 from y.2.2).trans_eq (F.2.2.2 p 1 (mem_insert_of_mem _ rfl)).symm⟩
    exact ⟨⟨fun p => ((F.2.2.1 p).orderIsoOfSurjective (F.1 p) (hF p)).toHomeomorph, F.2.1,
      fun p => ⟨F.2.2.2 p 0 (mem_insert _ _), F.2.2.2 p 1 (mem_insert_of_mem _ rfl)⟩⟩, rfl⟩

/-- The simplicial monoid of embeddings contracts to the identity. -/
theorem nonempty_homotopy (T : Set (Icc (0 : ℝ) 1)) : Nonempty (SSet.Homotopy
    (SSet.const (ULift.up 1))
    (𝟙 (StatementNotions.SimplicialMonoid.simplices.{0, 0}.obj (embeddings T)))) :=
  ⟨embeddingsContraction T⟩

end Embeddings

end PLBlob.OneBallSanity

end
