import Canon.Lemmas.LinearAlgebra.ProjectiveGeneralLinearGroup
import Canon.QuantumRep.SUn.MappingClassRep.Sanity
import Canon.QuantumRep.SUn.WittenReshetikhinTuraev
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Ray
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Tests for equivariant isomorphisms of projective spaces

* Between the projective spaces of two projective representations they are the equivalences of the
  representations: the maps induced by linear isomorphisms that carry one to the other up to
  scalars.
* Inverses and composites are isomorphisms, and on `P` the group acts by projective transformations.
* The flat sections of a projectivised bundle are the projective space of any one fibre.
* The projective line `K ∪ {∞}` with the Moebius transformations is that of the plane.
* No isomorphisms are: the exchange of two points that fixes all others, complex conjugation, and
  the identity for two different actions.
* The coordinates are all non-zero multiples of one vector and fill the space: a line in a plane,
  all vectors and the rays of a complex vector space do not give a projective space.
* The flat sections of the projectivised Verlinde bundle have complex lines as values.
-/

namespace QuantumRep.SUn.WRTSanity

open scoped LinearAlgebra.Projectivization

section

variable {K V W U P G : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup U] [Module K U] [Group G]

/-- The homogeneous coordinates of a point of `ℙ W` are the vectors that span it. -/
def Spans (x : ℙ K W) (w : W) : Prop :=
  ∃ hw : w ≠ 0, Projectivization.mk K w hw = x

/-- The action of `PGL(W)` on `ℙ W`. -/
noncomputable def action : LinearEquiv.ProjGenLinGroup K W →* Equiv.Perm (ℙ K W) :=
  QuotientGroup.lift _ (MulAction.toPermHom (W ≃ₗ[K] W) (ℙ K W)) fun A hA => by
    obtain ⟨c, hc⟩ := LinearEquiv.mem_center_iff_exists_smul.1 hA
    refine Equiv.ext (Projectivization.ind fun v hv => ?_)
    exact (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨c, (hc v).symm⟩

theorem action_mk (A : W ≃ₗ[K] W) (x : ℙ K W) : action (QuotientGroup.mk A) x = A • x :=
  rfl

/-- The coordinates of the line through `v` are the non-zero multiples of `v`. -/
theorem spans_mk {v w : W} (hv : v ≠ 0) :
    Spans (Projectivization.mk K v hv) w ↔ ∃ c : K, c ≠ 0 ∧ w = c • v := by
  refine ⟨fun ⟨hw, he⟩ => ?_, fun ⟨c, hc, hw⟩ => ⟨hw ▸ smul_ne_zero hc hv,
    (Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨c, hw.symm⟩⟩⟩
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 he
  exact ⟨c, c.ne_zero, hc.symm⟩

/-- In the coordinates of `ℙ W` a map is linear exactly when it is the projectivisation. -/
theorem spans_iff {L : V ≃ₗ[K] W} {e : ℙ K V ≃ ℙ K W} :
    (∀ (v : V) (hv : v ≠ 0) (w : W), Spans (e (Projectivization.mk K v hv)) w ↔
      ∃ c : K, c ≠ 0 ∧ w = c • L v) ↔
    ∀ x, e x = Projectivization.map L.toLinearMap L.injective x := by
  refine ⟨fun h x => ?_, fun h v hv w => by rw [h, Projectivization.map_mk]; exact spans_mk _⟩
  induction x using Projectivization.ind with | h v hv => ?_
  obtain ⟨hw, he⟩ := (h v hv (L v)).2 ⟨1, one_ne_zero, (one_smul K _).symm⟩
  exact he.symm

/-- Automorphisms with the same action on the projective space are equal in `PGL(W)`. -/
theorem mk_eq_mk_of_smul_eq {A B : W ≃ₗ[K] W} (h : ∀ x : ℙ K W, A • x = B • x) :
    (QuotientGroup.mk A : LinearEquiv.ProjGenLinGroup K W) = QuotientGroup.mk B := by
  obtain ⟨c, hc⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent (R := K)
    (f := (A⁻¹ * B : W ≃ₗ[K] W).toLinearMap) fun v hv => by
      have hv0 : v ≠ 0 := hv.ne_zero 0
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ (A.map_ne_zero_iff.2 hv0)
        (B.map_ne_zero_iff.2 hv0)).1 (h (Projectivization.mk K v hv0))
      have hv' : v = c • A⁻¹ (B v) := by
        rw [← map_smul]
        exact (A.symm_apply_apply v).symm.trans (congrArg A.symm hc.symm)
      exact one_ne_zero (LinearIndependent.pair_iff.1 hv 1 (-c) (by
        rw [one_smul, neg_smul, ← sub_eq_add_neg, sub_eq_zero]
        exact hv')).1
  have hs : ∀ v, (A⁻¹ * B) v = c • v := fun v => LinearMap.congr_fun hc v
  refine QuotientGroup.eq.2 (Subgroup.mem_center_iff.2 fun g => LinearEquiv.ext fun v => ?_)
  exact (congrArg g (hs v)).trans ((map_smul g c v).trans (hs (g v)).symm)

/-- **Equivalence of projective representations.** Between the projective spaces of two projective
representations, the equivariant isomorphisms are the maps induced by the linear isomorphisms that
carry one representation to the other, up to scalars. -/
theorem iff_exists_equivalence (a : G →* LinearEquiv.ProjGenLinGroup K V)
    (b : G →* LinearEquiv.ProjGenLinGroup K W) (e : ℙ K V ≃ ℙ K W) :
    IsEquivariantProjectiveIso Spans a (action.comp b) e ↔
      ∃ L : V ≃ₗ[K] W, (∀ x, e x = Projectivization.map L.toLinearMap L.injective x) ∧
        ∀ f (A : V ≃ₗ[K] V), a f = QuotientGroup.mk A →
          b f = QuotientGroup.mk (L.symm ≪≫ₗ A ≪≫ₗ L) := by
  have key : ∀ (L : V ≃ₗ[K] W) (A : V ≃ₗ[K] V) (x : ℙ K V),
      Projectivization.map L.toLinearMap L.injective (A • x) =
        (L.symm ≪≫ₗ A ≪≫ₗ L) • Projectivization.map L.toLinearMap L.injective x := fun L A x => by
    induction x using Projectivization.ind with | h v hv => ?_
    simp [Projectivization.map_mk]
  refine ⟨fun ⟨⟨L, hL⟩, h⟩ => ⟨L, spans_iff.1 hL, fun f A hA => ?_⟩, fun ⟨L, hL, h⟩ =>
    ⟨⟨L, spans_iff.2 hL⟩, fun f A hA x => ?_⟩⟩
  · obtain ⟨B, hB⟩ := QuotientGroup.mk_surjective (b f)
    rw [← hB]
    refine mk_eq_mk_of_smul_eq fun y => ?_
    obtain ⟨x, rfl⟩ := e.surjective y
    have h1 := h f A hA x
    rw [MonoidHom.comp_apply, ← hB, action_mk] at h1
    rw [← h1, spans_iff.1 hL, spans_iff.1 hL, key]
  · rw [MonoidHom.comp_apply, h f A hA, action_mk, hL, hL, key]

/-- The identity of `ℙ W` intertwines the action of the projective linear group with itself. -/
theorem refl :
    IsEquivariantProjectiveIso Spans (MonoidHom.id (LinearEquiv.ProjGenLinGroup K W)) action
      (Equiv.refl (ℙ K W)) :=
  ⟨⟨LinearEquiv.refl K W, fun _ hv _ => spans_mk hv⟩, fun _ A hA x => by
    rw [← action_mk A x, ← hA]
    rfl⟩

/-- The inverse of an equivariant isomorphism is one. -/
theorem symm {a : G →* LinearEquiv.ProjGenLinGroup K V} {b : G →* LinearEquiv.ProjGenLinGroup K W}
    {e : ℙ K V ≃ ℙ K W} (h : IsEquivariantProjectiveIso Spans a (action.comp b) e) :
    IsEquivariantProjectiveIso Spans b (action.comp a) e.symm := by
  obtain ⟨L, hL, h⟩ := (iff_exists_equivalence a b e).1 h
  refine (iff_exists_equivalence b a e.symm).2 ⟨L.symm, fun y => ?_, fun f B hB => ?_⟩
  · rw [Equiv.symm_apply_eq, hL]
    induction y using Projectivization.ind
    simp [Projectivization.map_mk]
  · obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (a f)
    rw [← hA]
    have h1 := (h f A hA.symm).symm.trans hB
    obtain ⟨c, hc⟩ := LinearEquiv.mk_eq_mk_iff_exists_smul.1 h1
    refine LinearEquiv.mk_eq_mk_iff_exists_smul.2 ⟨c, fun v => ?_⟩
    simpa [Units.smul_def] using congrArg L.symm (hc (L v))

/-- Equivariant isomorphisms compose. -/
theorem trans {a : G →* LinearEquiv.ProjGenLinGroup K V} {b : G →* LinearEquiv.ProjGenLinGroup K W}
    {coord : P → U → Prop} {ρ : G →* Equiv.Perm P} {e : ℙ K V ≃ ℙ K W} {e' : ℙ K W ≃ P}
    (h : IsEquivariantProjectiveIso Spans a (action.comp b) e)
    (h' : IsEquivariantProjectiveIso coord b ρ e') :
    IsEquivariantProjectiveIso coord a ρ (e.trans e') := by
  obtain ⟨⟨L', hL'⟩, h'⟩ := h'
  obtain ⟨L, hL, h⟩ := (iff_exists_equivalence a b e).1 h
  refine ⟨⟨L.trans L', fun v hv w => ?_⟩, fun f A hA x => ?_⟩
  · rw [Equiv.trans_apply, hL, Projectivization.map_mk]
    exact hL' _ _ _
  · rw [Equiv.trans_apply, Equiv.trans_apply, ← h' f _ (h f A hA), hL, hL]
    congr 1
    induction x using Projectivization.ind
    simp [Projectivization.map_mk]

/-- **The group acts on `P` by projective transformations**: in coordinates `ρ` is a projective
representation `b`, equivalent to `a`. -/
theorem exists_coordinate_representation {a : G →* LinearEquiv.ProjGenLinGroup K V}
    {coord : P → W → Prop} {ρ : G →* Equiv.Perm P} {e : ℙ K V ≃ P}
    (h : IsEquivariantProjectiveIso coord a ρ e) :
    ∃ b : G →* LinearEquiv.ProjGenLinGroup K W, ∀ f (B : W ≃ₗ[K] W), b f = QuotientGroup.mk B →
      ∀ y w, coord y w → coord (ρ f y) (B w) := by
  obtain ⟨⟨L, hL⟩, h⟩ := h
  choose A hA using fun f => QuotientGroup.mk_surjective (a f)
  refine ⟨MonoidHom.mk' (fun f => QuotientGroup.mk (L.symm ≪≫ₗ A f ≪≫ₗ L)) fun f g => ?_,
    fun f B hB y w hw => ?_⟩
  · obtain ⟨c, hc⟩ := LinearEquiv.mk_eq_mk_iff_exists_smul.1
      ((hA (f * g)).trans ((map_mul a f g).trans (congrArg₂ (· * ·) (hA f) (hA g)).symm) :
        (QuotientGroup.mk (A (f * g)) : LinearEquiv.ProjGenLinGroup K V) =
          QuotientGroup.mk (A f * A g))
    refine LinearEquiv.mk_eq_mk_iff_exists_smul.2 ⟨c, fun w => ?_⟩
    simpa [Units.smul_def] using congrArg L (hc (L.symm w))
  · obtain ⟨x, rfl⟩ := e.surjective y
    induction x using Projectivization.ind with | h v hv => ?_
    obtain ⟨c, hc, rfl⟩ := (hL v hv w).1 hw
    obtain ⟨d, hd⟩ := LinearEquiv.mk_eq_mk_iff_exists_smul.1 hB
    rw [← h f (A f) (hA f).symm, Projectivization.smul_mk]
    refine (hL _ _ _).2 ⟨d * c, mul_ne_zero d.ne_zero hc, ?_⟩
    rw [hd]
    simp [Units.smul_def, smul_smul]

end

section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {ι : Type*} {W : ι → Type*}
  [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]

/-- The flat sections of a projectivised bundle with fibres `W i`, in which `t i j` is the parallel
transport from `i` to `j`. -/
abbrev FlatSections (t : ∀ i j, W i ≃ₗ[K] W j) : Type _ :=
  {x : ∀ i, ℙ K (W i) //
    ∀ i j, Projectivization.map (t i j).toLinearMap (t i j).injective (x i) = x j}

/-- **Flat sections exist.**  Over a base on which the parallel transport does not depend on the
path, the flat sections are the projective space of a fibre, and a projective representation on
this fibre acts on them. -/
theorem exists_flatSections {t : ∀ i j, W i ≃ₗ[K] W j} (ht : ∀ i j k v, t j k (t i j v) = t i k v)
    {G : Type*} [Group G] (i : ι) (a : G →* LinearEquiv.ProjGenLinGroup K (W i)) :
    ∃ (ρ : G →* Equiv.Perm (FlatSections t)) (e : ℙ K (W i) ≃ FlatSections t),
      IsEquivariantProjectiveIso (fun x => Spans (x.1 i)) a ρ e := by
  have hi : ∀ v, t i i v = v := fun v => (t i i).injective (ht i i i v)
  have hmap : ∀ x : ℙ K (W i), Projectivization.map (t i i).toLinearMap (t i i).injective x = x :=
    fun x => by
      induction x using Projectivization.ind
      simp [Projectivization.map_mk, hi]
  let e : ℙ K (W i) ≃ FlatSections t :=
    { toFun := fun x => ⟨fun j => Projectivization.map (t i j).toLinearMap (t i j).injective x,
        fun j k => by
          induction x using Projectivization.ind
          simp [Projectivization.map_mk, ht]⟩
      invFun := fun x => x.1 i
      left_inv := hmap
      right_inv := fun x => Subtype.ext (funext fun j => x.2 i j) }
  refine ⟨e.permCongrHom.toMonoidHom.comp (action.comp a), e,
    ⟨LinearEquiv.refl K _, fun v hv w => ?_⟩, fun f A hA x => ?_⟩
  · exact (iff_of_eq (congrArg (Spans · w) (hmap _))).trans (spans_mk hv)
  · simp [hA, action_mk]

/-- **Flat sections.**  The values of the flat sections of a projectivised bundle at any point of
the base are homogeneous coordinates: an equivariant isomorphism for one point is one for all. -/
theorem flatSections_independent (t : ∀ i j, W i ≃ₗ[K] W j) {G : Type*} [Group G]
    {a : G →* LinearEquiv.ProjGenLinGroup K V} {ρ : G →* Equiv.Perm (FlatSections t)}
    {e : ℙ K V ≃ FlatSections t} {i : ι}
    (h : IsEquivariantProjectiveIso (fun x => Spans (x.1 i)) a ρ e) (j : ι) :
    IsEquivariantProjectiveIso (fun x => Spans (x.1 j)) a ρ e := by
  obtain ⟨⟨L, hL⟩, h⟩ := h
  refine ⟨⟨L.trans (t i j), fun v hv w => ?_⟩, h⟩
  have h1 : ∀ w, Spans ((e (Projectivization.mk K v hv)).1 j) w ↔
      Spans ((e (Projectivization.mk K v hv)).1 i) ((t i j).symm w) := fun w => by
    rw [← (e (Projectivization.mk K v hv)).2 i j]
    generalize (e (Projectivization.mk K v hv)).1 i = y
    induction y using Projectivization.ind with | h u hu => ?_
    rw [Projectivization.map_mk]
    refine ⟨fun ⟨hw, he⟩ => ⟨(t i j).symm.map_ne_zero_iff.2 hw, ?_⟩, fun ⟨hw, he⟩ =>
      ⟨(t i j).symm.map_ne_zero_iff.1 hw, ?_⟩⟩
    · obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).1 he
      exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨c, by simp [← hc]⟩
    · obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).1 he
      exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨c, by
        rw [← (t i j).apply_symm_apply w, ← hc]
        simp⟩
  refine (h1 w).trans ((hL v hv _).trans (exists_congr fun c => and_congr_right fun _ => ?_))
  rw [LinearEquiv.symm_apply_eq, map_smul]
  rfl

end

section

variable {K : Type*} [Field K] [DecidableEq K]

open OnePoint

/-- The homogeneous coordinates of the points of `K ∪ {∞}`: those of `t` are the multiples of
`(t, 1)`, those of `∞` the multiples of `(1, 0)`. -/
def lineCoord (y : OnePoint K) (w : Fin 2 → K) : Prop :=
  ∃ c : K, c ≠ 0 ∧ w = c • y.elim ![1, 0] fun t => ![t, 1]

/-- The projective representation of `GL(2, K)` on the plane. -/
noncomputable def planeRepresentation :
    GL (Fin 2) K →* LinearEquiv.ProjGenLinGroup K (Fin 2 → K) :=
  (QuotientGroup.mk' _).comp
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv K (Fin 2 → K)).toMonoidHom.comp
      (Matrix.GeneralLinearGroup.toLin (n := Fin 2) (R := K)).toMonoidHom)

/-- These are the coordinates of the points of the projective line of the plane. -/
theorem lineCoord_iff (y : OnePoint K) (w : Fin 2 → K) :
    lineCoord y w ↔ Spans (equivProjectivization K y) w := by
  cases y <;> exact (spans_mk _).symm

/-- **Moebius transformations.**  The projective line `K ∪ {∞}` with the transformations
`t ↦ (a t + b) / (c t + d)` is the projective space of the plane with the action of the matrices. -/
theorem moebius : IsEquivariantProjectiveIso lineCoord planeRepresentation
    (MulAction.toPermHom (GL (Fin 2) K) (OnePoint K)) (equivProjectivization K).symm := by
  refine ⟨⟨LinearEquiv.refl K _, fun v hv w => ?_⟩, fun g A hA x => ?_⟩
  · rw [lineCoord_iff, Equiv.apply_symm_apply, spans_mk]
    rfl
  · obtain ⟨c, hc⟩ := LinearEquiv.mk_eq_mk_iff_exists_smul.1 hA
    rw [MulAction.toPermHom_apply, MulAction.toPerm_apply, Equiv.symm_apply_eq,
      equivProjectivization_smul, Equiv.apply_symm_apply]
    induction x using Projectivization.ind with | h v hv => ?_
    exact (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨c, (hc v).symm⟩

end

/-- Moebius transformations of the rational line. -/
theorem moebius_rat : IsEquivariantProjectiveIso (K := ℚ) lineCoord planeRepresentation
    (MulAction.toPermHom (GL (Fin 2) ℚ) (OnePoint ℚ)) (OnePoint.equivProjectivization ℚ).symm :=
  moebius

/-- The point `[x : y]` of the rational projective line. -/
def point (x y : ℚ) (h : (x, y) ≠ 0) : ℙ ℚ (ℚ × ℚ) :=
  Projectivization.mk ℚ (x, y) h

/-- A linear isomorphism of the plane that is an equivariant isomorphism of projective lines takes
a vector to coordinates of its image. -/
theorem exists_smul_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {e : ℙ K V ≃ ℙ K V}
    {L : V ≃ₗ[K] V} (hL : ∀ (v : V) (hv : v ≠ 0) (w : V), Spans (e (Projectivization.mk K v hv)) w ↔
      ∃ c : K, c ≠ 0 ∧ w = c • L v) {v w : V} (hv : v ≠ 0) (hw : w ≠ 0)
    (h : e (Projectivization.mk K v hv) = Projectivization.mk K w hw) : ∃ c : K, L v = c • w := by
  obtain ⟨c, -, hc⟩ := (spans_mk hw).1 (h ▸ (hL v hv (L v)).2 ⟨1, one_ne_zero, (one_smul K _).symm⟩)
  exact ⟨c, hc⟩

open Classical in
/-- Non-example: exchanging the two coordinate points and fixing all other points of the
projective line is no isomorphism of projective spaces. -/
theorem not_isEquivariantProjectiveIso_swap :
    ¬ IsEquivariantProjectiveIso (G := Unit) Spans 1 1
      (Equiv.swap (point 1 0 (by simp)) (point 0 1 (by simp))) := by
  rintro ⟨⟨L, hL⟩, -⟩
  have fixed : ∀ x y : ℚ, x ≠ 0 → y ≠ 0 → (L (x, y)).1 * y = (L (x, y)).2 * x := fun x y hx hy => by
    obtain ⟨c, hc⟩ := exists_smul_eq hL (v := (x, y)) (w := (x, y)) (by simp [hx]) (by simp [hx])
      (Equiv.swap_apply_of_ne_of_ne
        (fun e => by
          obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℚ _ _ _ _).1 e
          exact hy (by simpa using (congrArg Prod.snd hc).symm))
        fun e => by
          obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℚ _ _ _ _).1 e
          exact hx (by simpa using (congrArg Prod.fst hc).symm))
    rw [hc]
    simp
    ring
  have h10 : (L (1, 0)).1 = 0 := by
    obtain ⟨c, hc⟩ := exists_smul_eq hL (v := ((1 : ℚ), (0 : ℚ))) (w := (0, 1)) (by simp) (by simp)
      (Equiv.swap_apply_left _ _)
    simp [hc]
  have h01 : (L (0, 1)).2 = 0 := by
    obtain ⟨c, hc⟩ := exists_smul_eq hL (v := ((0 : ℚ), (1 : ℚ))) (w := (1, 0)) (by simp) (by simp)
      (Equiv.swap_apply_right _ _)
    simp [hc]
  have e : ∀ x y : ℚ, L (x, y) = x • L (1, 0) + y • L (0, 1) := fun x y => by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  have h11 := fixed 1 1 one_ne_zero one_ne_zero
  have h12 := fixed 1 2 one_ne_zero two_ne_zero
  rw [e] at h11 h12
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, h10, h01]
    at h11 h12
  have h0 : L (1, 0) = 0 := Prod.ext h10 (by simp only [Prod.snd_zero]; linarith)
  simp at h0

/-- Complex conjugation of the coordinates of the complex plane. -/
def conjugation : ℂ × ℂ →ₛₗ[starRingEnd ℂ] ℂ × ℂ where
  toFun v := (starRingEnd ℂ v.1, starRingEnd ℂ v.2)
  map_add' v w := by simp
  map_smul' c v := by simp

/-- Complex conjugation of the complex projective line. -/
noncomputable def conjugate : ℙ ℂ (ℂ × ℂ) ≃ ℙ ℂ (ℂ × ℂ) :=
  Function.Involutive.toPerm (Projectivization.map conjugation fun _ _ h =>
    Prod.ext (RingHom.injective _ (congrArg Prod.fst h))
      (RingHom.injective _ (congrArg Prod.snd h))) fun x => by
    induction x using Projectivization.ind with | h v hv => ?_
    simp [Projectivization.map_mk, conjugation]

/-- Non-example: complex conjugation takes lines to lines, but it is no isomorphism of complex
projective spaces. -/
theorem not_isEquivariantProjectiveIso_conjugate :
    ¬ IsEquivariantProjectiveIso (G := Unit) Spans 1 1 conjugate := by
  rintro ⟨⟨L, hL⟩, -⟩
  have h : ∀ v : ℂ × ℂ, v ≠ 0 → ∃ c : ℂ, L v = c • conjugation v := fun v hv =>
    exists_smul_eq hL hv _ rfl
  obtain ⟨a, ha⟩ := h (1, 0) (by simp)
  obtain ⟨b, hb⟩ := h (0, 1) (by simp)
  obtain ⟨c, hc⟩ := h (1, 1) (by simp)
  obtain ⟨d, hd⟩ := h (1, Complex.I) (by simp)
  have e : ∀ x y : ℂ, L (x, y) = x • L (1, 0) + y • L (0, 1) := fun x y => by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  rw [e, ha, hb] at hc hd
  simp only [conjugation, LinearMap.coe_mk, AddHom.coe_mk, map_one, map_zero, Complex.conj_I,
    Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero, zero_add, Prod.mk.injEq,
    one_mul, mul_neg] at hc hd
  have ha0 : a = 0 := by
    have h1 : Complex.I * (2 * a) = 0 := by
      linear_combination hd.2 + Complex.I * (hc.1 - hc.2 + hd.1)
    simpa using h1
  rw [ha0, zero_smul, L.map_eq_zero_iff] at ha
  simp at ha

/-- The exchange of the coordinates of the plane. -/
def exchange : (ℚ × ℚ) ≃ₗ[ℚ] ℚ × ℚ :=
  LinearEquiv.prodComm ℚ ℚ ℚ

/-- Non-example: the identity does not intertwine the action of the automorphisms of the rational
plane on the projective line with the trivial one. -/
theorem not_isEquivariantProjectiveIso_trivialAction :
    ¬ IsEquivariantProjectiveIso (K := ℚ) (V := ℚ × ℚ) Spans (QuotientGroup.mk' _) 1
      (Equiv.refl (ℙ ℚ (ℚ × ℚ))) := by
  rintro ⟨-, h⟩
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℚ _ _ _ _).1
    (h exchange exchange rfl (Projectivization.mk ℚ (1, 0) (by simp)))
  simpa [exchange] using congrArg Prod.snd hc

/-- Non-example: the point of a one-dimensional space does not identify it with a plane, though
an injective linear map gives its coordinates. -/
theorem not_isEquivariantProjectiveIso_line_in_plane :
    ¬ IsEquivariantProjectiveIso (K := ℚ) (G := Unit)
      (fun (_ : ℙ ℚ ℚ) (w : ℚ × ℚ) => w ≠ 0 ∧ w.2 = 0) 1 1 (Equiv.refl _) := by
  rintro ⟨⟨L, -⟩, -⟩
  exact absurd L.finrank_eq (by simp)

/-- Non-example: when every vector counts as coordinates of every point, the coordinates are not
those of a linear isomorphism. -/
theorem not_isEquivariantProjectiveIso_all_vectors :
    ¬ IsEquivariantProjectiveIso (G := Unit) (fun (_ : ℙ ℚ ℚ) (_ : ℚ) => True) 1 1
      (Equiv.refl _) := by
  rintro ⟨⟨L, hL⟩, -⟩
  obtain ⟨c, hc, h0⟩ := (hL 1 one_ne_zero 0).1 trivial
  simp [hc] at h0

/-- Non-example: the rays of a complex vector space, its non-zero vectors up to positive numbers,
are not its projective space, as a vector and its negative give two of them. -/
theorem not_isEquivariantProjectiveIso_rays {V G : Type*} [AddCommGroup V] [Module ℂ V]
    [Nontrivial V] [Group G] (a : G →* LinearEquiv.ProjGenLinGroup ℂ V)
    (ρ : G →* Equiv.Perm (Module.Ray ℝ V)) (e : ℙ ℂ V ≃ Module.Ray ℝ V) :
    ¬ IsEquivariantProjectiveIso (fun x (w : V) => ∃ hw : w ≠ 0, rayOfNeZero ℝ w hw = x) a ρ e := by
  rintro ⟨⟨L, hL⟩, -⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨h₁, e₁⟩ := (hL v hv (L v)).2 ⟨1, one_ne_zero, (one_smul ℂ _).symm⟩
  obtain ⟨h₂, e₂⟩ := (hL v hv (-L v)).2 ⟨-1, neg_ne_zero.2 one_ne_zero, (neg_one_smul ℂ _).symm⟩
  exact h₁ (eq_zero_of_sameRay_self_neg ((ray_eq_iff h₁ h₂).1 (e₁.trans e₂.symm)))

/-- The values of a flat section of the projectivised Verlinde bundle at a point of Teichmüller
space are all the non-zero complex multiples of one. -/
theorem isValueAt_smul_iff {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {k : ℕ+} {u}
    {hu : Q.IsProjectiveHitchinConnection k u} {h} (hh : IsTeichmullerPoint h)
    {x : Q.FlatProjectiveSection k u hu} {v} (hv : Q.IsValueAt k u hu h x v) (w) :
    Q.IsValueAt k u hu h x w ↔ ∃ a : ℂ, a ≠ 0 ∧ w = a • v := by
  refine ⟨fun hw => (MappingClassRep.Sanity.isValueAt_line hh hv hw).2.2, ?_⟩
  rintro ⟨a, ha, rfl⟩
  obtain ⟨T, rfl, rfl⟩ := hv
  refine ⟨⟨fun h => a • T.1 h, fun x hx => ⟨Submodule.smul_mem _ a (T.2.1 x hx).1,
    smul_ne_zero ha (T.2.1 x hx).2⟩, fun x x' hx hx' e => ?_, fun c hc t => ?_⟩,
    Quotient.sound fun x _ => ⟨a⁻¹, by simp [smul_smul, inv_mul_cancel₀ ha]⟩, rfl⟩
  · obtain ⟨b, hb⟩ := T.2.2.1 x x' hx hx' e
    exact ⟨b, by beta_reduce; rw [hb, smul_comm]⟩
  · obtain ⟨b, hb⟩ := T.2.2.2 c hc t
    refine ⟨b, fun p => ((hb p).const_mul a).congr_deriv ?_⟩
    simp only [map_smul, Pi.smul_apply, smul_eq_mul]
    ring

end QuantumRep.SUn.WRTSanity
