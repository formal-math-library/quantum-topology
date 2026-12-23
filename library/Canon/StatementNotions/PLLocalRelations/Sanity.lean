import Canon.Lemmas.FurtherNotions.AlexanderTrick
import Canon.Lemmas.StatementNotions.PLBlobs.Fields
import Canon.Lemmas.StatementNotions.PLBlobs.Summands
import Canon.Lemmas.StatementNotions.PLFields.Functions
import Canon.Lemmas.StatementNotions.PLFields.Homeomorphisms
import Canon.Lemmas.StatementNotions.PLFields.Points
import Canon.Models.StatementNotions.PLManifold.GluedHomotopy
import Canon.StatementNotions.PLFields.Sanity
import Canon.StatementNotions.PLLocalRelations

/-!
# Tests for local relations

* For maps to a space, the differences of maps that are homotopic relative to the boundary generate
  a local relation.  Two maps are equivalent if and only if they are homotopic.
* For points labelled in a commutative algebra, every ideal gives a local relation, and the fields
  on a ball modulo the relations are the quotient algebra.  If the labels on an interval may be
  multiplied, the relations are those of an ideal.
* If a ball is the union of a ball and another part, a relation `u` on the first and a field `r` on the
  second give the relation `u • r`, whose terms are the unique glued fields.
* In general, relations with different boundary values are independent; if the boundary value
  determines the fields, as for maps to a discrete space, then every field is null or occurs in no
  relation.  There are relations as soon as two different fields are extended isotopic, collar maps
  included, homeomorphisms of a ball that fix the boundary act trivially, and gluing preserves
  equivalence.
-/

noncomputable section

namespace PLBlob.PLLocalRelationsSanity

open Set PLFieldsSanity

universe w

variable {n : ℕ} {K : Type w} [CommRing K]

/-! ### Maps to a space -/

section Maps

variable (K) (T : Type) [TopologicalSpace T]

/-- Homotopy of maps relative to the boundary. -/
def homotopySetoid (B : Manifold (n + 1)) : Setoid ((maps (n + 1) T).Field B) where
  r x y := x.1.HomotopicRel y.1 (range B.incl)
  iseqv := ⟨fun _ => .refl _, fun h => h.symm, fun h h' => h.trans h'⟩

/-- The class of a combination of maps in the free module on the homotopy classes. -/
def classMap (B : Manifold (n + 1)) : ((maps (n + 1) T).Field B →₀ K) →ₗ[K]
    Quotient (homotopySetoid T B) →₀ K :=
  Finsupp.lmapDomain K K (Quotient.mk (homotopySetoid T B))

/-- The relations on `B` with boundary value `b`: the combinations of maps with this boundary value
that vanish on homotopy classes. -/
def homotopyRel (B : Manifold (n + 1)) (b : (maps (n + 1) T).Field B.boundary) :
    Submodule K ((maps (n + 1) T).Field B →₀ K) :=
  Finsupp.supported K K {x | (maps (n + 1) T).bd x = b} ⊓ LinearMap.ker (classMap K T B)

variable {K T}

theorem bd_apply {B : Manifold (n + 1)} (x : (maps (n + 1) T).Field B) (p : B.boundary) :
    ((maps (n + 1) T).bd x).1 p = x.1 (B.incl p) :=
  congrFun ((maps (n + 1) T).restricts_bd x) p

/-- Homotopic maps have the same boundary value. -/
theorem bd_eq {B : Manifold (n + 1)} {x y : (maps (n + 1) T).Field B} (h : homotopySetoid T B x y) :
    (maps (n + 1) T).bd x = (maps (n + 1) T).bd y :=
  Subtype.ext (ContinuousMap.ext fun p => by
    rw [bd_apply, bd_apply]
    exact h.fst_eq_snd (mem_range_self p))

/-- The difference of two homotopic maps is a relation. -/
theorem sub_mem_homotopyRel {B : Manifold (n + 1)} {x y : (maps (n + 1) T).Field B}
    (h : homotopySetoid T B x y) :
    Finsupp.single x 1 - Finsupp.single y 1 ∈ homotopyRel K T B ((maps (n + 1) T).bd x) := by
  refine ⟨sub_mem (Finsupp.single_mem_supported K _ rfl)
    (Finsupp.single_mem_supported K _ (bd_eq h).symm), ?_⟩
  show classMap K T _ _ = 0
  rw [map_sub, classMap, Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, Finsupp.mapDomain_single, Quotient.sound h, sub_self]

/-- A map between fields that preserves homotopy takes relations to relations. -/
theorem mapDomain_mem {B B' : Manifold (n + 1)} {b b'} {u : (maps (n + 1) T).Field B →₀ K}
    (hu : u ∈ homotopyRel K T B b) (F : (maps (n + 1) T).Field B → (maps (n + 1) T).Field B')
    (hb : ∀ x ∈ u.support, (maps (n + 1) T).bd (F x) = b')
    (hF : ∀ x ∈ u.support, ∀ y ∈ u.support, homotopySetoid T B x y →
      homotopySetoid T B' (F x) (F y)) : u.mapDomain F ∈ homotopyRel K T B' b' := by
  classical
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hx)
    exact hb y hy
  · rcases u.support.eq_empty_or_nonempty with h | ⟨x₀, -⟩
    · rw [Finsupp.support_eq_empty.1 h, Finsupp.mapDomain_zero]
      exact zero_mem _
    let G (κ : Quotient (homotopySetoid T B)) : Quotient (homotopySetoid T B') :=
      if h : ∃ x ∈ u.support, Quotient.mk _ x = κ then Quotient.mk _ (F h.choose)
      else Quotient.mk _ (F x₀)
    have hG : ∀ x ∈ u.support, Quotient.mk (homotopySetoid T B') (F x) = G (Quotient.mk _ x) :=
      fun x hx => by
        have h : ∃ y ∈ u.support, Quotient.mk (homotopySetoid T B) y = Quotient.mk _ x :=
          ⟨x, hx, rfl⟩
        rw [show G (Quotient.mk _ x) = Quotient.mk _ (F h.choose) from dif_pos h]
        exact Quotient.sound (hF x hx _ h.choose_spec.1 (Quotient.exact h.choose_spec.2.symm))
    show Finsupp.mapDomain (Quotient.mk _) (Finsupp.mapDomain F u) = 0
    rw [← Finsupp.mapDomain_comp, Finsupp.mapDomain_congr (f := Quotient.mk _ ∘ F)
      (g := G ∘ Quotient.mk _) hG, Finsupp.mapDomain_comp]
    have h0 : Finsupp.mapDomain (Quotient.mk (homotopySetoid T B)) u = 0 := hu.2
    rw [h0, Finsupp.mapDomain_zero]

variable (K T)

/-- **Homotopy relations**: the combinations of maps with given boundary value that vanish on
homotopy classes. -/
def homotopyRelations : LocalRelations (maps (n + 1) T) K where
  rel B _ b := homotopyRel K T B b
  bd_eq_of_mem hu x hx := hu.1 hx
  map_rel _ _ := SystemOfFields.map_lmapDomain_eq (rel := homotopyRel K T) fun e _ _ hu => by
    refine mapDomain_mem hu _ (fun x hx => ?_) fun x _ y _ hxy => ?_
    · rw [SystemOfFields.bd_map, hu.1 hx]
    · have key (x) : ((maps (n + 1) T).map e x).1.comp ⟨e, map_continuous e⟩ = x.1 :=
        ContinuousMap.ext fun p => (congrFun ((maps (n + 1) T).restricts_map e x) p).symm
      refine GluingSequence.homotopicRel (.homeo e) ?_
      change (((maps (n + 1) T).map e x).1.comp ⟨e, map_continuous e⟩).HomotopicRel
        (((maps (n + 1) T).map e y).1.comp ⟨e, map_continuous e⟩) _
      rwa [key, key]
  sub_mem_of_extendedIsotopic _ _ _ h :=
    h.1.1 ▸ sub_mem_homotopyRel (homotopicRel_of_extendedIsotopic h.2)
  ideal _ _ h _ glued _ _ _ hij hu hr := by
    refine mapDomain_mem hu glued (fun x hx => (hr x hx).2.2) fun x hx y hy hxy => ?_
    obtain ⟨hx1, hx2, -⟩ := hr x hx
    obtain ⟨hy1, hy2, -⟩ := hr y hy
    refine h.homotopicRel (hij.homotopicRel ?_ fun p =>
      (congrFun hx2 p).symm.trans (congrFun hy2 p))
    have key {x} (hx : (maps (n + 1) T).Restricts (h.proj ∘ _) (glued x) x) :
        ((glued x).1.comp ⟨h.proj, h.isPL_proj.continuous⟩).comp ⟨_, hij.isPL_left.continuous⟩ =
          x.1 := ContinuousMap.ext fun p => (congrFun hx p).symm
    rw [key hx1, key hy1]
    exact hxy

variable {K T}

/-- Two maps with the same boundary value are equivalent if and only if they are homotopic relative
to the boundary. -/
theorem sub_mem_iff [Nontrivial K] {B : Manifold (n + 1)} (hB : B.IsBall)
    {x y : (maps (n + 1) T).Field B} :
    Finsupp.single x 1 - Finsupp.single y 1 ∈
        (homotopyRelations K T).rel B hB ((maps (n + 1) T).bd x) ↔
      x.1.HomotopicRel y.1 (range B.incl) := by
  constructor
  · intro h
    have h' : classMap K T B (Finsupp.single x 1 - Finsupp.single y 1) = 0 := h.2
    rw [map_sub, classMap, Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, Finsupp.mapDomain_single, sub_eq_zero] at h'
    exact Quotient.exact (Finsupp.single_left_injective one_ne_zero h')
  · exact fun h => sub_mem_homotopyRel h

/-- The relations are generated by the differences of homotopic maps. -/
theorem rel_eq_span {B : Manifold (n + 1)} (hB : B.IsBall) (b) :
    (homotopyRelations K T).rel B hB b = Submodule.span K {u | ∃ x y : (maps (n + 1) T).Field B,
      (maps (n + 1) T).bd x = b ∧ x.1.HomotopicRel y.1 (range B.incl) ∧
        u = Finsupp.single x 1 - Finsupp.single y 1} := by
  classical
  refine le_antisymm (fun u hu => ?_) (Submodule.span_le.2 ?_)
  · let σ (x : (maps (n + 1) T).Field B) := (Quotient.mk (homotopySetoid T B) x).out
    have hσ (x : (maps (n + 1) T).Field B) : x.1.HomotopicRel (σ x).1 (range B.incl) :=
      (homotopySetoid T B).symm (Quotient.mk_out x)
    have h0 : u.mapDomain σ = 0 := by
      rw [show σ = Quotient.out ∘ Quotient.mk _ from rfl, Finsupp.mapDomain_comp,
        show u.mapDomain (Quotient.mk _) = 0 from hu.2, Finsupp.mapDomain_zero]
    have h1 : u = u.sum fun x a => a • (Finsupp.single x (1 : K) - Finsupp.single (σ x) 1) := by
      simp only [smul_sub, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.sum_sub]
      rw [Finsupp.sum_single, ← Finsupp.mapDomain, h0, sub_zero]
    rw [h1]
    exact Submodule.sum_mem _ fun x hx => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨x, σ x, hu.1 hx, hσ x, rfl⟩)
  · rintro u ⟨x, y, rfl, h, rfl⟩
    exact sub_mem_homotopyRel h

end Maps

/-- **Collar maps count**: every local relation identifies an injective function on the interval
with a function that is constant near the end. -/
theorem exists_injective_sub_mem : ∃ x y : (functions 1 ℝ).Field interval, Function.Injective x.1 ∧
    (∃ t, (y.1 ⁻¹' {t}).Infinite) ∧ ∀ U : LocalRelations (functions 1 ℝ) ℚ, Finsupp.single x 1 -
      Finsupp.single y 1 ∈ U.rel interval ⟨.refl _⟩ ((functions 1 ℝ).bd x) := by
  obtain ⟨C, hC, hb, -⟩ := exists_collaringHomeo
  obtain ⟨ρ, hl, hr, -⟩ := C.exists_retraction
  have h : ExtendedIsotopic (functions 1 ℝ) (M := interval) ⟨interval.coord, le_rfl⟩
      ⟨interval.coord ∘ ρ, le_rfl⟩ :=
    .rel _ _ (.inr ⟨C, ⟨_, zero_le_one⟩, ⟨_, le_rfl⟩, rfl, rfl,
      funext fun m => congrArg interval.coord (hl m).symm,
      funext fun e => congrArg interval.coord (hr e).symm⟩)
  refine ⟨_, _, fun p q h => interval.ext h, ⟨1, ?_⟩, fun U =>
    U.sub_mem_of_extendedIsotopic _ _ _ ⟨⟨rfl, (bd_eq_of_extendedIsotopic _ h).symm⟩, h⟩⟩
  have h2 : (interval.coord '' {p | 2⁻¹ < interval.coord p}).Infinite :=
    (Ioo_infinite (show (2⁻¹ : ℝ) < 1 by norm_num)).mono fun t ht =>
      ⟨interval.mk t ⟨by linarith [ht.1], ht.2.le⟩, ht.1, rfl⟩
  refine h2.of_image.mono fun p hp => ?_
  rcases C.proj_cases p with ⟨m, rfl⟩ | ⟨e, rfl⟩
  · have hp : 2⁻¹ < interval.coord _ := hp
    linarith [hC m, (interval.coord_mem m).2]
  · exact (congrArg interval.coord (hr e)).trans (hb _)

/-! ### Labelled points -/

section Points

variable {A : Type} [CommRing A] [Algebra K A]

/-- Gluing a fixed field multiplies the evaluation by the product of its labels. -/
theorem evaluation_mapDomain {P R Z B : Manifold (n + 1)} {i : P → Z} {j : R → Z}
    (h : GluingSequence Z B) (hij : Manifold.IsSum i j) {r : (points (n + 1) A).Field R}
    {glued : (points (n + 1) A).Field P → (points (n + 1) A).Field B}
    {u : (points (n + 1) A).Field P →₀ K}
    (hu : ∀ x ∈ u.support, (points (n + 1) A).Restricts (h.proj ∘ i) (glued x) x ∧
      (points (n + 1) A).Restricts (h.proj ∘ j) (glued x) r) :
    evaluation K A B (u.mapDomain glued) = evaluation K A P u * labelProd r := by
  rw [evaluation, Finsupp.linearCombination_mapDomain]
  refine (Finsupp.sum_congr fun x hx => ?_).trans (Finsupp.sum_mul (labelProd r) u).symm
  exact (congrArg _ (labelProd_glue h hij (hu x hx).1 (hu x hx).2)).trans
    (smul_mul_assoc _ _ _).symm

/-- There is one boundary value. -/
theorem boundaryField_ext {X : Manifold (n + 1)} (b b' : (points (n + 1) A).Field X.boundary) :
    b = b' :=
  Subtype.ext ((b.2.2.2.2 n.lt_succ_self).trans (b'.2.2.2.2 n.lt_succ_self).symm)

variable (K) in
/-- **The local relation of an ideal**: the combinations of labelled points that are evaluated in
the ideal. -/
def idealRelations (J : Ideal A) : LocalRelations (points (n + 1) A) K where
  rel B _ _ := (J.restrictScalars K).comap (evaluation K A B)
  bd_eq_of_mem _ _ _ := boundaryField_ext _ _
  map_rel _ _ := SystemOfFields.map_lmapDomain_eq
    (rel := fun B _ => (J.restrictScalars K).comap (evaluation K A B)) fun e _ u hu => by
      show evaluation K A _ _ ∈ J
      rwa [evaluation_map]
  sub_mem_of_extendedIsotopic _ _ _ h := by
    show evaluation K A _ _ ∈ J
    rw [map_sub, evaluation_single, evaluation_single, labelProd_eq_of_extendedIsotopic h, sub_self]
    exact J.zero_mem
  ideal _ _ h r glued _ _ u hij hu hr := by
    show evaluation K A _ _ ∈ J
    rw [evaluation_mapDomain h hij fun x hx => ⟨(hr x hx).1, (hr x hx).2.1⟩]
    exact J.mul_mem_right _ hu

/-- **The fields on a ball modulo the relations** are the quotient of the algebra of labels, for
every boundary value. -/
def quotientEquiv (J : Ideal A) {B : Manifold (n + 1)} (hB : B.IsBall) (b) :
    (((points (n + 1) A).Field B →₀ K) ⧸ (idealRelations K J).rel B hB b) ≃ₗ[K]
      A ⧸ J.restrictScalars K :=
  (Submodule.quotEquivOfEq _ _ (by rw [LinearMap.ker_comp, Submodule.ker_mkQ]; rfl)).trans
    (((J.restrictScalars K).mkQ ∘ₗ evaluation K A B).quotKerEquivOfSurjective
      ((J.restrictScalars K).mkQ_surjective.comp (evaluation_surjective hB)))

/-- **Local relations are ideals**: if the points on an interval may be multiplied, the relations
are those of an ideal. -/
theorem exists_ideal (U : LocalRelations (points 1 A) K) (b)
    (hU : LinearMap.ker (evaluation K A interval) ≤ U.rel interval ⟨.refl _⟩ b) :
    ∃ J : Ideal A,
      U.rel interval ⟨.refl _⟩ b = (J.restrictScalars K).comap (evaluation K A interval) := by
  let N := (U.rel interval ⟨.refl _⟩ b).map (evaluation K A interval)
  have hN : U.rel interval ⟨.refl _⟩ b = N.comap (evaluation K A interval) := by
    rw [Submodule.comap_map_eq, sup_eq_left.2 hU]
  refine ⟨{ N with smul_mem' := ?_ }, hN⟩
  rintro c _ ⟨u, hu, rfl⟩
  obtain ⟨r, rfl⟩ := exists_labelProd_eq (B := interval) ⟨.refl _⟩ c
  obtain ⟨p, q, -, -, h⟩ := interval.exists_isCover_halves
  obtain ⟨Z, i, j, hij⟩ := PLTopology.exists_isSum interval interval
  let g := PLTopology.gluingOfCover hij h
  have hg (x : (points 1 A).Field interval) : ∃ w, (points 1 A).Restricts (g.proj ∘ i) w x ∧
      (points 1 A).Restricts (g.proj ∘ j) w r := by
    obtain ⟨z, hz, hz'⟩ := (points 1 A).exists_sum hij x r
    obtain ⟨w, hw⟩ := (points 1 A).exists_glue g z (noPoints A g.seam zero_le_one)
      (funext fun s => (apply_incl z (mem_range_self (g.fst s))).symm)
      (funext fun s => (apply_incl z (mem_range_self (g.snd s))).symm)
    exact ⟨w, (points 1 A).restricts_comp hw hz, (points 1 A).restricts_comp hw hz'⟩
  choose glued hg using hg
  refine ⟨u.mapDomain glued, U.ideal _ _ (.glue g (.homeo (.refl _))) r glued hij hu fun x _ =>
    ⟨(hg x).1, (hg x).2, boundaryField_ext _ _⟩, ?_⟩
  rw [evaluation_mapDomain (.glue g (.homeo (.refl _))) hij fun x _ => hg x]
  exact mul_comm _ _

end Points

/-! ### Consequences of the laws -/

section Laws

variable {S : SystemOfFields (n + 1)} (U : LocalRelations S K)

/-- Relations with different boundary values are independent. -/
theorem disjoint_rel {B : Manifold (n + 1)} (hB : B.IsBall) {b b' : S.Field B.boundary}
    (h : b ≠ b') : Disjoint (U.rel B hB b) (U.rel B hB b') := by
  refine Submodule.disjoint_def.2 fun u hu hu' => Finsupp.support_eq_empty.1 ?_
  exact Finset.eq_empty_of_forall_notMem fun x hx =>
    h ((U.bd_eq_of_mem hu x hx).symm.trans (U.bd_eq_of_mem hu' x hx))

/-- **A zero-one law**: if a field on a ball is determined by its boundary value and the coefficients
form a field, then it is null or occurs in no relation. -/
theorem rel_eq_bot_or_eq_span {K : Type w} [Field K] (U : LocalRelations S K) {B : Manifold (n + 1)}
    (hB : B.IsBall) {x : S.Field B} (h : ∀ y, S.bd y = S.bd x → y = x) :
    U.rel B hB (S.bd x) = ⊥ ∨ U.rel B hB (S.bd x) = Submodule.span K {Finsupp.single x 1} := by
  refine (nonzero_span_atom _ (Finsupp.single_ne_zero.2 one_ne_zero)).le_iff.1 fun w hw => ?_
  have hx : w = Finsupp.single x (w x) := Finsupp.support_subset_singleton.1 fun y hy =>
    Finset.mem_singleton.2 (h y (U.bd_eq_of_mem hw y hy))
  exact Submodule.mem_span_singleton.2
    ⟨w x, by rw [Finsupp.smul_single, smul_eq_mul, mul_one, ← hx]⟩

/-- **For maps to a discrete space** a local relation is a set of points of the space: a constant map
is null if its value belongs to the set, and there are no other relations. -/
theorem exists_nullSet {K : Type w} [Field K] {T : Type} [TopologicalSpace T] [DiscreteTopology T]
    (U : LocalRelations (maps (n + 1) T) K) : ∃ N : Set T,
      ∀ {B : Manifold (n + 1)} (hB : B.IsBall) (x : (maps (n + 1) T).Field B),
        U.rel B hB ((maps (n + 1) T).bd x) =
          Submodule.span K {u | range x.1 ⊆ N ∧ u = Finsupp.single x 1} := by
  let C := cubeManifold (n + 1)
  have hC : C.IsBall := ⟨.refl _⟩
  let c (t : T) : (maps (n + 1) T).Field C := ⟨.const _ t, le_rfl⟩
  refine ⟨{t | Finsupp.single (c t) 1 ∈ U.rel C hC ((maps (n + 1) T).bd (c t))},
    fun {B} hB x => ?_⟩
  have hcon := hB.preconnectedSpace
  obtain ⟨u⟩ := id hB
  obtain ⟨p, -⟩ := (PLManifoldSanity.range_incl_cubeManifold (k := n)
    ⟨fun _ => 0, fun _ => le_rfl, fun _ => zero_le_one⟩).2 ⟨0, .inl rfl⟩
  let b := (Manifold.Homeo.boundary u).symm p
  have hx (y : (maps (n + 1) T).Field B) (h : (maps (n + 1) T).bd y = (maps (n + 1) T).bd x) :
      y = x := Subtype.ext <| ContinuousMap.ext fun q => by
    rw [hcon.constant y.1.continuous (y := B.incl b), hcon.constant x.1.continuous (y := B.incl b),
      ← bd_apply y, ← bd_apply x, h]
  have hN (t) (ht : t ∈ range x.1) :
      Finsupp.single (c t) 1 ∈ U.rel C hC ((maps (n + 1) T).bd (c t)) ↔
        Finsupp.single x 1 ∈ U.rel B hB ((maps (n + 1) T).bd x) := by
    have hu : (maps (n + 1) T).map u x = c t := by
      obtain ⟨q, rfl⟩ := ht
      exact (maps (n + 1) T).restricts_homeo_iff.1 (funext fun r => hcon.constant x.1.continuous)
    have h := Function.LeftInverse.injective
      ((maps (n + 1) T).map_map_symm (PLHomeo.symm u : C.Homeo B))
    rw [← hu, SystemOfFields.bd_map, ← U.map_rel hB hC u, ← Finsupp.mapDomain_single]
    exact (Finsupp.mapDomain_injective h).mem_set_image
  have hb := mem_range_self (f := x.1) (B.incl b)
  rcases rel_eq_bot_or_eq_span U hB hx with h | h
  · rw [h, eq_comm, Submodule.span_eq_bot]
    rintro _ ⟨h', rfl⟩
    exact (Submodule.mem_bot K).1 (h ▸ (hN _ hb).1 (h' hb))
  · rw [h]
    refine congrArg (Submodule.span K) (Set.ext fun w => (and_iff_right fun t ht => ?_).symm)
    exact (hN t ht).2 (h ▸ Submodule.mem_span_singleton_self _)

/-- There are relations as soon as two different fields are extended isotopic. -/
theorem rel_ne_bot [Nontrivial K] {B : Manifold (n + 1)} (hB : B.IsBall) {x y : S.Field B}
    (h : ExtendedIsotopic S x y) (hxy : x ≠ y) : U.rel B hB (S.bd x) ≠ ⊥ := fun h0 => by
  have h1 := U.sub_mem_of_extendedIsotopic hB x y
    ⟨⟨rfl, (bd_eq_of_extendedIsotopic S h).symm⟩, h⟩
  rw [h0, Submodule.mem_bot, sub_eq_zero] at h1
  exact hxy (Finsupp.single_left_injective one_ne_zero h1)

/-- **A homeomorphism of a ball that fixes the boundary acts trivially** modulo the relations, since
it is isotopic to the identity by Alexander's trick. -/
theorem sub_map_mem {B : Manifold (n + 1)} (hB : B.IsBall) {e : B.Homeo B}
    (he : ∀ p, e (B.incl p) = B.incl p) (x : S.Field B) :
    Finsupp.single x 1 - Finsupp.single (S.map e x) 1 ∈ U.rel B hB (S.bd x) := by
  have h : ExtendedIsotopic S x (S.map e x) := .rel _ _ <| .inl ⟨e,
    FurtherNotions.AlexanderTrick.isIsotopicToId hB fun _ ⟨p, hp⟩ => hp ▸ he p, S.restricts_map e x⟩
  exact U.sub_mem_of_extendedIsotopic hB _ _ ⟨⟨rfl, (bd_eq_of_extendedIsotopic S h).symm⟩, h⟩

/-- **The ideal law for two pieces**: let the ball `B` be the union of a ball `P` and a manifold `R`
that meet in a common part of their boundaries.  The fields `x • r` on `B` that are glued from fields
`x` on `P` with a given boundary value and a fixed field `r` on `R` exist and are unique, and if `u` is
a relation, then so is `u • r`. -/
theorem exists_glued_mem {P R B : Manifold (n + 1)} {N : Manifold n} {p : P → B} {q : R → B}
    {c : N → P.boundary} {c' : N → R.boundary} (h : PLTopology.IsCover p q c c') (hP : P.IsBall)
    (hB : B.IsBall) {x₀ : S.Field P} {r : S.Field R} {y : S.Field N}
    (hx : S.Restricts (P.incl ∘ c) x₀ y) (hr : S.Restricts (R.incl ∘ c') r y) :
    ∃ glued : S.Field P → S.Field B,
      (∀ x, S.bd x = S.bd x₀ → ∀ w, S.Restricts p w x ∧ S.Restricts q w r ↔ w = glued x) ∧
        ∀ u ∈ U.rel P hP (S.bd x₀), u.mapDomain glued ∈ U.rel B hB (S.bd (glued x₀)) := by
  classical
  obtain ⟨Z, i, j, hij⟩ := PLTopology.exists_isSum P R
  let g := PLTopology.gluingOfCover hij h
  have hi : g.proj ∘ i = p := funext (PLTopology.gluingOfCover_proj_left hij h)
  have hj : g.proj ∘ j = q := funext (PLTopology.gluingOfCover_proj_right hij h)
  have key (x) (hxb : S.bd x = S.bd x₀) : ∃ w z, S.Restricts g.proj w z ∧ S.Restricts i z x ∧
      S.Restricts j z r := by
    obtain ⟨z, hz, hz'⟩ := S.exists_sum hij x r
    have h1 : S.Restricts (P.incl ∘ c) x y := by
      rwa [S.restricts_incl_comp_iff h.isPL_seam_left, hxb,
        ← S.restricts_incl_comp_iff h.isPL_seam_left]
    obtain ⟨w, hw⟩ := S.exists_glue g z y (S.restricts_comp (f := i) hz h1)
      (S.restricts_comp (f := j) hz' hr)
    exact ⟨w, z, hw, hz, hz'⟩
  let glued (x : S.Field P) : S.Field B :=
    if hx : S.bd x = S.bd x₀ then (key x hx).choose else (key x₀ rfl).choose
  have hg (x) (hx : S.bd x = S.bd x₀) : ∃ z, S.Restricts g.proj (glued x) z ∧
      S.Restricts i z x ∧ S.Restricts j z r := by
    simp only [glued, dif_pos hx]
    exact (key x hx).choose_spec
  refine ⟨glued, fun x hx w => ?_, fun u hu =>
    U.ideal hP hB (.glue g (.homeo (.refl _))) r glued hij hu fun x hxu => ?_⟩
  · obtain ⟨z, h1, h2, h3⟩ := hg x hx
    refine ⟨fun hw => S.eq_of_restricts_surjective g.proj_surjective
      (S.restricts_sum hij h2 h3 (hi ▸ hw.1) (hj ▸ hw.2)) h1, ?_⟩
    rintro rfl
    exact ⟨hi ▸ S.restricts_comp h1 h2, hj ▸ S.restricts_comp h1 h3⟩
  · have hx := U.bd_eq_of_mem hu x hxu
    obtain ⟨z, h1, h2, h3⟩ := hg x hx
    obtain ⟨z₀, h4, h5, h6⟩ := hg x₀ rfl
    exact ⟨S.restricts_comp h1 h2, S.restricts_comp h1 h3,
      S.bd_eq_of_restricts_proj g h1 h4 (S.bd_eq_of_summands hij h2 h5 h3 h6 hx rfl)⟩

/-- **Locality**: if two fields on a part of a ball are equivalent, the results of gluing the same
field to both are equivalent. -/
theorem sub_mem_of_glue {P R Z B : Manifold (n + 1)} {i : P → Z} {j : R → Z} (hP : P.IsBall)
    (hB : B.IsBall) (hij : Manifold.IsSum i j) (h : GluingSequence Z B) {p p' : S.Field P}
    {r : S.Field R} {x x' : S.Field B} (hp : Finsupp.single p 1 - Finsupp.single p' 1 ∈
      U.rel P hP (S.bd p)) (hx : S.Restricts (h.proj ∘ i) x p) (hr : S.Restricts (h.proj ∘ j) x r)
    (hx' : S.Restricts (h.proj ∘ i) x' p') (hr' : S.Restricts (h.proj ∘ j) x' r)
    (hb : S.bd x' = S.bd x) : Finsupp.single x 1 - Finsupp.single x' 1 ∈ U.rel B hB (S.bd x) := by
  classical
  obtain rfl | hpp := eq_or_ne p p'
  · obtain ⟨z, hz, hz'⟩ := S.exists_sum hij p r
    rw [S.eq_of_restricts_surjective h.proj_surjective (S.restricts_sum hij hz hz' hx hr)
      (S.restricts_sum hij hz hz' hx' hr'), sub_self]
    exact zero_mem _
  · have h1 := U.ideal hP hB h r (fun q => if q = p then x else x') (b := S.bd x) hij hp
      fun q hq => by
        rcases Finset.mem_union.1 (Finsupp.support_sub hq) with hq | hq
        · obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hq)
          rw [if_pos rfl]
          exact ⟨hx, hr, rfl⟩
        · obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hq)
          rw [if_neg hpp.symm]
          exact ⟨hx', hr', hb⟩
    rwa [sub_eq_add_neg, ← Finsupp.single_neg, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
      Finsupp.mapDomain_single, if_pos rfl, if_neg hpp.symm, Finsupp.single_neg,
      ← sub_eq_add_neg] at h1

/-- A field that contains a null field is null. -/
theorem single_mem_of_glue {P R Z B : Manifold (n + 1)} {i : P → Z} {j : R → Z} (hP : P.IsBall)
    (hB : B.IsBall) (hij : Manifold.IsSum i j) (h : GluingSequence Z B) {p : S.Field P}
    {r : S.Field R} {x : S.Field B} (hp : Finsupp.single p 1 ∈ U.rel P hP (S.bd p))
    (hx : S.Restricts (h.proj ∘ i) x p) (hr : S.Restricts (h.proj ∘ j) x r) :
    Finsupp.single x 1 ∈ U.rel B hB (S.bd x) := by
  have h1 := U.ideal hP hB h r (fun _ => x) hij hp fun q hq => by
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hq)
    exact ⟨hx, hr, rfl⟩
  rwa [Finsupp.mapDomain_single] at h1

end Laws

end PLBlob.PLLocalRelationsSanity

end
