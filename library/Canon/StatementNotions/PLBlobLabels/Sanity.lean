import Canon.Lemmas.FurtherProofs.BlobGluing.FieldChains
import Canon.Lemmas.StatementNotions.PLBlobLabels.Empty
import Canon.Lemmas.StatementNotions.PLBlobLabels.Restriction
import Canon.Lemmas.StatementNotions.PLBlobLabels.Whole
import Canon.Lemmas.StatementNotions.PLManifold.CrossingSquares
import Canon.StatementNotions.PLBlobs.Sanity
import Canon.StatementNotions.PLLocalRelations.Sanity

/-!
# Tests for labelled blob diagrams

* Over a field of coefficients, gluing the labels into the field identifies the labelled diagrams
  with the combinations of fields that split along the configuration and restrict to local relations
  on the twigs, and forgetting a blob preserves the combination of fields.
* A linear map on the labelled diagrams is a function of fields and labels that is linear in the
  label of each twig and does not depend on the field inside the twigs.
* The labelled diagrams without blobs are the combinations of fields.  A blob that covers a ball
  carries the local relations on the ball, and two blobs that cover two balls carry their tensor
  product.
* If a blob is repeated in an ordered collection, then the signs of permutations make the labelled
  diagrams vanish.  Blobs that cross carry none either.
* Forgetting a blob that is disjoint from the other ones, and one of two nested blobs.
* For maps modulo homotopy, every configuration of blobs carries labelled diagrams, for instance two
  opposite quarters of a square, although the rest of the square is no manifold.
-/

noncomputable section

namespace PLBlob.PLBlobLabelsSanity

open Function LocalRelations SystemOfFields TensorProduct

universe w

variable {n : ℕ} {S : SystemOfFields (n + 1)} {X : Manifold (n + 1)}

open FurtherProofs.BlobGluing in
open Classical in
/-- **Labelled diagrams as combinations of fields.**  The terms of such a combination split along
the configuration.  The restrictions to a twig of the terms that agree outside this twig form a
local relation.  Forgetting a blob preserves the combination. -/
theorem exists_embedding {K : Type w} [Field K] (U : LocalRelations S K)
    (C : Set (S.Field X.boundary)) :
    ∃ E : ∀ Q : Finset (Blob X), U.Labels C Q →ₗ[K] (S.Field X →₀ K), (∀ Q, Injective (E Q)) ∧
      (∀ Q u, u ∈ LinearMap.range (E Q) ↔ (∀ x ∈ u.support, S.IsCut Q x ∧ S.bd x ∈ C) ∧
        ∀ t, Minimal (· ∈ Q) t → ∀ x ∈ u.support,
          (u.filter fun y => S.SameOutside t.map y x).mapDomain (S.restrict t) ∈ U.relOn t x) ∧
      ∀ {P Q a} {f : U.Labels C Q →ₗ[K] U.Labels C P}, IsForget a f → E P ∘ₗ f = E Q := by
  refine ⟨toFields U C, toFields_injective, fun Q u => ?_, fun {P Q a f} hf => ?_⟩
  · rw [range_toFields, isTwigs_val.mem_labels_iff]
    have hand : (∀ x ∈ u.support, x ∈ {x | S.bd x ∈ C} ∧ (ownCuts U X).IsCut Q x) ↔
        ∀ x ∈ u.support, S.IsCut Q x ∧ S.bd x ∈ C :=
      forall₂_congr fun x _ => and_comm.trans (and_congr_left' isCut_own)
    rw [hand]
    refine and_congr_right fun hu => Subtype.forall.trans (forall₂_congr fun t ht => ?_)
    have hcut {x} (hx : x ∈ u.support) : (ownCuts U X).IsCut {t} x :=
      Cuts.isCut_singleton (isCut_own.2 (hu x hx).1) ht.1
    refine (Cuts.mem_null_iff_support fun x => hcut).trans (forall₂_congr fun x _ => ?_)
    rw [Cuts.innerPart_eq_mapDomain]
    have : (u.filter fun y => (ownCuts U X).out t y = (ownCuts U X).out t x) =
        u.filter fun y => S.SameOutside t.map y x := by
      ext y
      by_cases hy : y ∈ u.support
      · simp only [Finsupp.filter_apply]
        exact if_congr (outside_eq_iff (hu y hy).1 ht.1) rfl rfl
      · rw [Finsupp.filter_apply, Finsupp.filter_apply, Finsupp.notMem_support_iff.1 hy, ite_self,
          ite_self]
    rw [this]
    rfl
  · have h : f = U.forget C hf.1 hf.2.1 := labels_hom_ext fun x v hx =>
      (hf.2.2 x v hx).trans ((U.isForget_forget C hf.1 hf.2.1).2.2 x v hx).symm
    exact LinearMap.ext fun z => (congrArg (fun f => toFields U C P (f z)) h).trans
      (toFields_forget hf.1 hf.2.1 z)

open FurtherProofs.BlobGluing in
/-- A diagram does not vanish if its field occurs in the labels of the twigs. -/
theorem diagram_ne_zero {K : Type w} [Field K] {U : LocalRelations S K}
    {C : Set (S.Field X.boundary)} {Q : Finset (Blob X)} {x : S.Field X}
    {v : ∀ b : Blob X, S.Field b.ball →₀ K} (hx : U.IsDiagram C Q x v)
    (hv : ∀ t, Minimal (· ∈ Q) t → v t (S.restrict t x) ≠ 0) : U.diagram C Q x v ≠ 0 := fun h0 => by
  classical
  have h := congr($(congrArg (toFields U C Q) h0) x)
  rw [toFields_diagram Q hx, if_pos ⟨hx.1, rfl⟩, map_zero, Finsupp.zero_apply,
    Finset.prod_eq_zero_iff] at h
  obtain ⟨t, -, ht⟩ := h
  exact hv t.1 t.2 ht

variable {K : Type w} [CommRing K] {U : LocalRelations S K} {C : Set (S.Field X.boundary)}
  {P Q : Finset (Blob X)} {x : S.Field X} {v : ∀ b : Blob X, S.Field b.ball →₀ K}

/-- **Universal property.** -/
theorem existsUnique_lift {A : Type*} [AddCommGroup A] [Module K A]
    {f : S.Field X → (∀ b : Blob X, S.Field b.ball →₀ K) → A} (hf : U.IsMultilinear C Q f) :
    ∃! g : U.Labels C Q →ₗ[K] A, ∀ x v, U.IsDiagram C Q x v → g (U.diagram C Q x v) = f x v :=
  let ⟨g, hg⟩ := hf.exists_lift
  ⟨g, hg, fun _ hg' => labels_hom_ext fun x v hx => (hg' x v hx).trans (hg x v hx).symm⟩

/-- The field inside a twig does not count. -/
theorem diagram_replace (hx : U.IsDiagram C Q x v) {t : Blob X} (ht : Minimal (· ∈ Q) t)
    (e : S.Field t.ball) : U.diagram C Q (S.replace t e x) v = U.diagram C Q x v :=
  LocalRelations.diagram_replace hx ht e

variable (U C) in
/-- **The labelled diagrams without blobs** are the combinations of fields. -/
theorem exists_equiv_empty : ∃ e : U.Labels C ∅ ≃ₗ[K] ({x : S.Field X // S.bd x ∈ C} →₀ K),
    ∀ x v, e (U.diagram C ∅ x.1 v) = Finsupp.single x 1 :=
  exists_empty_equiv U C

/-- The labelled diagrams vanish if those with a field and labels do. -/
theorem subsingleton_of_eq_zero (h : ∀ x v, U.IsDiagram C Q x v → U.diagram C Q x v = 0) :
    Subsingleton (U.Labels C Q) :=
  have h' := LinearMap.congr_fun (labels_hom_ext (f := .id) (g := 0) h)
  ⟨fun y z => (h' y).trans (h' z).symm⟩

/-- **One blob that covers a ball** carries the local relations on the ball.  If it is added around
other blobs, then the labelled diagrams do not change. -/
theorem exists_equiv_whole (U : LocalRelations S K) (hX : X.IsBall) (c : S.Field X.boundary) :
    ∃ b : Blob X, Surjective b.map ∧ Nonempty (U.Labels {c} {b} ≃ₗ[K] U.rel X hX c) ∧
      ∀ {C P Q} {f : U.Labels C Q →ₗ[K] U.Labels C P}, IsForget b f → P.Nonempty → Bijective f := by
  classical
  obtain ⟨b, h, hb⟩ := Blob.exists_whole hX
  refine ⟨b, hb ▸ EquivLike.surjective h, ?_, fun hf => hf.bijective_of_whole hb⟩
  by_cases h0 : ∃ x₀ : S.Field X, S.bd x₀ = c
  · obtain ⟨x₀, rfl⟩ := h0
    have hmap {k : ℕ} {Y Z : Manifold k} (e : Y.Homeo Z) : Injective (S.map e) :=
      fun _ y h => S.restricts_unique (S.restricts_homeo_iff.2 h) (S.restricts_map e y)
    have hmin : Minimal (· ∈ ({b} : Finset (Blob X))) b :=
      ⟨by simp, fun a ha _ => (Finset.mem_singleton.1 ha).ge⟩
    have hcut (x : S.Field X) : S.IsCut {b} x :=
      IsCut.of_whole hb (P := ∅) (by simp) ⟨_, .homeo (.refl _), x, S.restricts_id x, by simp⟩
    have hres (x : S.Field X) : S.map h (S.restrict b x) = x :=
      S.restricts_homeo_iff.1 (hb ▸ (hcut x).restricts (Finset.mem_singleton_self b))
    obtain ⟨F, hF⟩ : ∃ F : U.Labels {S.bd x₀} {b} →ₗ[K] (S.Field X →₀ K), ∀ x v,
        U.IsDiagram {S.bd x₀} {b} x v →
          F (U.diagram {S.bd x₀} {b} x v) = (v b).mapDomain (S.map h) := by
      refine IsMultilinear.exists_lift fun x v hx => ⟨fun v' hv => by rw [hv b hmin], fun t ht =>
        ⟨fun _ => rfl, ?_⟩⟩
      obtain rfl := Finset.mem_singleton.1 ht.1
      exact ⟨Finsupp.lmapDomain K K (S.map h) ∘ₗ Submodule.subtype _, fun u => by simp⟩
    have hd : U.IsDiagram {S.bd x₀} {b} x₀ 0 := ⟨⟨hcut x₀, rfl⟩, fun t _ => zero_mem _⟩
    obtain ⟨G, hG⟩ := exists_linearMap hd hmin
    have hFG (u) : F (G u) = u.1.mapDomain (S.map h) := by
      rw [hG, hF _ _ (hd.update u.2), update_self]
    have hinj : Injective G := fun u w huw => Subtype.ext <|
      Finsupp.mapDomain_injective (hmap h) ((hFG u).symm.trans (huw ▸ hFG w))
    have hsurj : Surjective G := by
      rw [← LinearMap.range_eq_top, ← Submodule.ker_mkQ (LinearMap.range G), LinearMap.ker_eq_top]
      refine labels_hom_ext fun x v hx => (Submodule.Quotient.mk_eq_zero _).2 ?_
      have hbd : S.bd (S.restrict b x₀) = S.bd (S.restrict b x) := hmap h.boundary <| by
        rw [← S.bd_map, ← S.bd_map, hres, hres, hx.1.2]
      have hx' : S.replace b (S.restrict b x) x₀ = x := by
        rw [← hres (S.replace _ _ _), (hcut x₀).restrict_replace_self hmin hbd, hres]
      have hv := hx.2 b hmin
      rw [relOn, ← hbd] at hv
      refine ⟨⟨v b, hv⟩, ?_⟩
      rw [hG, ← diagram_replace (hd.update hv) hmin (S.restrict b x), hx']
      exact diagram_congr fun t ht => by
        obtain rfl := Finset.mem_singleton.1 ht.1
        exact update_self ..
    refine ⟨(LinearEquiv.ofBijective G ⟨hinj, hsurj⟩).symm.trans <| (Submodule.equivMapOfInjective
      (Finsupp.lmapDomain K K (S.map h)) (Finsupp.mapDomain_injective (hmap h)) _).trans
        (.ofEq _ _ ?_)⟩
    rw [relOn, U.map_rel b.isBall_ball hX h, ← S.bd_map, hres]
  · have h1 : Subsingleton (U.Labels {c} {b}) :=
      subsingleton_of_eq_zero fun x v hx => absurd ⟨x, hx.1.2⟩ h0
    have h2 : Subsingleton (U.rel X hX c) := Submodule.subsingleton_iff_eq_bot.2 <|
      (Submodule.eq_bot_iff _).2 fun u hu => by_contra fun hu0 =>
        let ⟨x, hx⟩ := Finsupp.support_nonempty_iff.2 hu0
        h0 ⟨x, U.bd_eq_of_mem hu x hx⟩
    exact ⟨.ofSubsingleton _ _⟩

open Classical in
/-- **Two blobs that cover a disjoint union of two balls** carry the tensor product of the local
relations. -/
theorem exists_equiv_sum {Y Z : Manifold (n + 1)} {i : X → Z} {j : Y → Z} (h : Manifold.IsSum i j)
    (hX : X.IsBall) (hY : Y.IsBall) {x y z} (hx : S.Restricts i z x) (hy : S.Restricts j z y) :
    ∃ a b : Blob Z, Set.range a.map = Set.range i ∧ Set.range b.map = Set.range j ∧
      Nonempty (U.Labels {S.bd z} {a, b} ≃ₗ[K] U.rel X hX (S.bd x) ⊗[K] U.rel Y hY (S.bd y)) := by
  obtain ⟨a, ha, ⟨e⟩, -⟩ := exists_equiv_whole U hX (S.bd x)
  obtain ⟨b, hb, ⟨f⟩, -⟩ := exists_equiv_whole U hY (S.bd y)
  have hE (x' y' z') (hx' : S.Restricts i z' x') (hy' : S.Restricts j z' y') :
      S.bd z' ∈ ({S.bd z} : Set (S.Field Z.boundary)) ↔
        S.bd x' ∈ ({S.bd x} : Set (S.Field X.boundary)) ∧
          S.bd y' ∈ ({S.bd y} : Set (S.Field Y.boundary)) :=
    ⟨fun hz => ⟨S.bd_eq_of_restricts_summand h hx' hx hz,
      S.bd_eq_of_restricts_summand (PLTopology.IsSum.symm h) hy' hy hz⟩,
        fun ⟨hbx, hby⟩ => S.bd_eq_of_summands h hx' hx hy' hy hbx hby⟩
  have hR : ∀ c, c ∈ ({a.push h.isPart, b.push (PLTopology.IsSum.symm h).isPart} : Finset _) ↔
      (∃ d ∈ ({a} : Finset (Blob X)), d.push h.isPart = c) ∨
        ∃ d ∈ ({b} : Finset (Blob Y)), d.push (PLTopology.IsSum.symm h).isPart = c := by
    simp [eq_comm]
  obtain ⟨g, hg⟩ := exists_isUnion (U := U) h
    (fun x' y' z' hx' hy' hc hd => (hE x' y' z' hx' hy').2 ⟨hc, hd⟩) hR
  refine ⟨_, _, ?_, ?_, ⟨(LinearEquiv.ofBijective _ (hg.bijective h hR hE)).symm.trans
    (TensorProduct.congr e f)⟩⟩
  · rw [Blob.map_push, Set.range_comp, (ha.comp (EquivLike.surjective _)).range_eq, Set.image_univ]
  · rw [Blob.map_push, Set.range_comp, (hb.comp (EquivLike.surjective _)).range_eq, Set.image_univ]

/-- Without local relations there are no labelled diagrams with blobs. -/
theorem subsingleton_of_rel_eq_bot (hU : ∀ B hB c, U.rel B hB c = ⊥) (hQ : Q.Nonempty) :
    Subsingleton (U.Labels C Q) :=
  subsingleton_of_eq_zero fun x v hx => by
    classical
    obtain ⟨t, ht⟩ := Q.exists_minimal hQ
    obtain ⟨f, hf⟩ := exists_linearMap hx ht
    have hv : (⟨v t, hx.2 t ht⟩ : U.relOn t x) = 0 :=
      Subtype.ext ((Submodule.mem_bot K).1 (hU _ _ _ ▸ hx.2 t ht))
    simpa [hv] using (hf ⟨v t, hx.2 t ht⟩).symm

open Classical in
/-- **Repeated blobs.**  Ordered collections of blobs that differ by a permutation are identified by
its sign.  If a blob is repeated and `2` is invertible, then this makes all labelled diagrams
vanish, so it is enough to consider distinct blobs. -/
theorem span_sub_sign_smul [Invertible (2 : K)] {m : ℕ} (B : Fin m → Blob X) :
    Submodule.span K {z : U.Labels C (Finset.univ.image B) | ∃ (σ : Equiv.Perm (Fin m)) (y : _),
      B ∘ σ = B ∧ z = y - (σ.sign : ℤ) • y} = if Injective B then ⊥ else ⊤ := by
  split_ifs with hB
  · refine Submodule.span_eq_bot.2 ?_
    rintro _ ⟨σ, y, hσ, rfl⟩
    obtain rfl : σ = 1 := Equiv.ext fun i => hB (congrFun hσ i)
    simp
  · simp only [Injective, not_forall] at hB
    obtain ⟨i, j, hij, h⟩ := hB
    refine Submodule.eq_top_iff'.2 fun z => Submodule.subset_span ⟨.swap i j, (⅟2 : K) • z,
      funext fun l => ?_, ?_⟩
    · rw [comp_apply, Equiv.swap_apply_def]
      split_ifs with h1 h2
      exacts [h1 ▸ hij.symm, h2 ▸ hij, rfl]
    · rw [Equiv.Perm.sign_swap h]
      simp only [Units.val_neg, Units.val_one, neg_smul, one_smul, sub_neg_eq_add]
      rw [← two_smul K, smul_smul, mul_invOf_self, one_smul]

/-- Blobs that cross carry no labelled diagrams. -/
theorem subsingleton_of_le_of_le {a b c : Blob X} (ha : a ∈ Q) (hb : b ∈ Q) (hca : c ≤ a)
    (hcb : c ≤ b) (hab : ¬a ≤ b) (hba : ¬b ≤ a) : Subsingleton (U.Labels C Q) :=
  subsingleton_of_eq_zero fun _ _ hx => ((hx.1.1.le_or_le ha hb hca hcb).elim hab hba).elim

/-- Exactly one linear map forgets a blob. -/
theorem existsUnique_isForget {a : Blob X} (ha : a ∉ P) (hQ : ∀ b, b ∈ Q ↔ b = a ∨ b ∈ P) :
    ∃! f : U.Labels C Q →ₗ[K] U.Labels C P, IsForget a f :=
  let ⟨f, hf⟩ := exists_isForget hQ ha
  ⟨f, hf, fun _ hg => labels_hom_ext fun x v hx => (hg.2.2 x v hx).trans (hf.2.2 x v hx).symm⟩

/-- Forgetting a blob lowers the number of blobs by one. -/
theorem card_eq_of_isForget {a : Blob X} {f : U.Labels C Q →ₗ[K] U.Labels C P}
    (hf : IsForget a f) : Q.card = P.card + 1 := by
  classical
  rw [← Finset.card_insert_of_notMem hf.1]
  exact congrArg _ (Finset.ext fun b => (hf.2.1 b).trans Finset.mem_insert.symm)

/-- **Forgetting a blob that is disjoint from the other ones** glues its label to the field outside
of it. -/
theorem forget_disjoint {a : Blob X} {f : U.Labels C Q →ₗ[K] U.Labels C P} (hf : IsForget a f)
    (hx : U.IsDiagram C Q x v) (hP : ∀ b ∈ P, ¬a ≤ b ∧ ¬b ≤ a) :
    f (U.diagram C Q x v) = (v a).sum fun e c => c • U.diagram C P (S.replace a e x) v :=
  hf.sum hx ⟨(hf.2.1 a).2 (.inl rfl), fun b hb hba => ((hf.2.1 b).1 hb).elim (fun h => h.ge)
    fun hb => absurd hba (hP b hb).2⟩ fun b hb hab => (hP b hb.1).1 hab.le

section

variable [DecidableEq (Blob X)] {a b : Blob X} (hab : a < b) (hx : U.IsDiagram C {a, b} x v)
include hab hx

/-- **Forgetting the inner one of two nested blobs**: the outer blob inherits the glued label. -/
theorem forget_inner {f : U.Labels C {a, b} →ₗ[K] U.Labels C {b}} (hf : IsForget a f) :
    f (U.diagram C {a, b} x v) = U.diagram C {b} x
      (update v b ((v a).mapDomain fun e => S.restrict b (S.replace a e x))) :=
  (hf.glue hx fun _ => ⟨b, ⟨by simp, fun c hc _ => (Finset.mem_singleton.1 hc).ge⟩, hab⟩).trans <|
    diagram_congr fun t ht => by
      obtain rfl := Finset.mem_singleton.1 ht.1
      rw [update_self, gluedLabels, if_pos hab]

/-- **Forgetting the outer one of two nested blobs** preserves the label of the inner one. -/
theorem forget_outer {f : U.Labels C {a, b} →ₗ[K] U.Labels C {a}} (hf : IsForget b f) :
    f (U.diagram C {a, b} x v) = U.diagram C {a} x v :=
  hf.eq hx (by simp [or_comm]) fun hb => hb.not_lt (by simp) hab

end

/-! ### Maps modulo homotopy -/

section Homotopy

open PLFieldsSanity PLManifoldSanity PLLocalRelationsSanity

variable {K : Type w} [Field K] {T : Type} [TopologicalSpace T]

/-- If all paths in `T` are closed, then there are no homotopy relations of maps to `T`. -/
theorem homotopyRel_eq_bot (hT : ∀ γ : C(unitInterval, T), γ 0 = γ 1) {B : Manifold (n + 1)}
    (hB : B.IsBall) (c : (maps (n + 1) T).Field B.boundary) :
    (homotopyRelations K T).rel B hB c = ⊥ := by
  obtain ⟨u⟩ := id hB
  have : PathConnectedSpace (cubeManifold (n + 1)) := isPathConnected_iff_pathConnectedSpace.1
    ((convex_Icc _ _).isPathConnected ⟨0, le_rfl, fun _ => zero_le_one⟩)
  have hpath : PathConnectedSpace B :=
    u.symm.toHomeomorph.surjective.pathConnectedSpace u.symm.toHomeomorph.continuous
  have hconst (x : (maps (n + 1) T).Field B) (p q : B) : x.1 p = x.1 q := by
    simpa using hT (x.1.comp (PathConnectedSpace.somePath p q).toContinuousMap)
  obtain ⟨p, -⟩ := (range_incl_cubeManifold (k := n)
    ⟨fun _ => 0, fun _ => le_rfl, fun _ => zero_le_one⟩).2 ⟨0, .inl rfl⟩
  let b := (Manifold.Homeo.boundary u).symm p
  have heq {x y : (maps (n + 1) T).Field B} (h : (maps (n + 1) T).bd x = (maps (n + 1) T).bd y) :
      x = y := Subtype.ext <| ContinuousMap.ext fun q => by
    rw [hconst x q (B.incl b), hconst y q (B.incl b), ← bd_apply y, ← bd_apply x, h]
  refine (Submodule.eq_bot_iff _).2 fun v hv => Finsupp.ext fun x => ?_
  by_contra hx
  have hv' : v = .single x (v x) := Finsupp.support_subset_singleton.1 fun y hy =>
    Finset.mem_singleton.2 (heq ((hv.1 hy).trans (hv.1 (Finsupp.mem_support_iff.2 hx)).symm))
  have h0 : classMap K T B v = 0 := hv.2
  rw [hv', classMap, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    Finsupp.single_eq_zero] at h0
  exact hx h0

/-- **Maps modulo homotopy**: every configuration of blobs carries labelled diagrams that do not
vanish, unless all paths in `T` are closed. -/
theorem nontrivial_labels_iff {X : Manifold (n + 1)} {Q : Finset (Blob X)} (hQ : Q.Nonempty)
    {x₀ : (maps (n + 1) T).Field X} (hx₀ : (maps (n + 1) T).IsCut Q x₀) :
    Nontrivial ((homotopyRelations (n := n) K T).Labels .univ Q) ↔
      ∃ γ : C(unitInterval, T), γ 0 ≠ γ 1 := by
  classical
  refine ⟨fun hL => ?_, fun ⟨γ, hγ⟩ => ?_⟩
  · by_contra! h0
    exact not_nontrivial_iff_subsingleton.2
      (subsingleton_of_rel_eq_bot (fun B hB c => homotopyRel_eq_bot h0 hB c) hQ) hL
  let x : (maps (n + 1) T).Field X := ⟨.const _ (γ 0), le_rfl⟩
  have key (b : Blob X) : ∃ y : (maps (n + 1) T).Field b.ball,
      (maps (n + 1) T).restrict b x ≠ y ∧
        ((maps (n + 1) T).restrict b x).1.HomotopicRel y.1 (Set.range b.ball.incl) := by
    obtain ⟨p, hp⟩ := b.exists_notMem_rim
    have hc : IsClosed (Set.range b.ball.incl) :=
      (isCompact_range b.ball.isPL_incl.continuous).isClosed
    obtain ⟨h, h0, h1, hI⟩ := exists_continuous_zero_one_of_isClosed hc isClosed_singleton
      (Set.disjoint_singleton_right.2 hp)
    let H : C(unitInterval × b.ball, T) := γ.comp ⟨fun q => q.1 * ⟨h q.2, hI q.2⟩, by fun_prop⟩
    have hx (q : b.ball) : ((maps (n + 1) T).restrict b x).1 q = γ 0 :=
      PLBlobsSanity.restrict_apply b x q
    refine ⟨⟨H.comp ⟨fun q => (1, q), by fun_prop⟩, le_rfl⟩, fun h' => hγ ?_, ⟨{
      toContinuousMap := H
      map_zero_left := fun q => ?_
      map_one_left := fun q => rfl
      prop' := fun t q hq => ?_ }⟩⟩
    · have := congrArg (fun z : (maps (n + 1) T).Field b.ball => z.1 p) h'
      simp only [hx] at this
      refine this.trans (congrArg γ (Subtype.ext ?_))
      simp [h1 rfl]
    · refine (congrArg γ (Subtype.ext ?_)).trans (hx q).symm
      simp
    · refine (congrArg γ (Subtype.ext ?_)).trans (hx q).symm
      simp [h0 hq]
  choose y hy hxy using key
  let v (b : Blob X) : (maps (n + 1) T).Field b.ball →₀ K :=
    .single ((maps (n + 1) T).restrict b x) 1 - .single (y b) 1
  obtain ⟨M, h, -, -, hM⟩ := hx₀
  refine ⟨_, 0, diagram_ne_zero (x := x) (v := v) ⟨⟨⟨M, h, _, PLBlobsSanity.splits_maps h x, hM⟩,
    trivial⟩, fun t _ => sub_mem_homotopyRel (hxy t)⟩ fun t _ => ?_⟩
  simp [v, (hy t).symm]

open Classical in
/-- **Two opposite quarters of a square** carry labelled diagrams, although the rest of the square
is no manifold. -/
theorem exists_quarters (K : Type w) [Field K] : ∃ a b : Blob (cubeManifold 2),
    Set.range a.map = {p : cube 2 | p.1 0 ≤ 1 / 2 ∧ p.1 1 ≤ 1 / 2} ∧
    Set.range b.map = {p : cube 2 | 1 / 2 ≤ p.1 0 ∧ 1 / 2 ≤ p.1 1} ∧
    (∀ (R : Manifold 2) (r : R → cubeManifold 2), Continuous r → Injective r →
      Set.range r ≠ closure (Set.range a.map ∪ Set.range b.map)ᶜ) ∧
    ∃ (S : SystemOfFields 2) (U : LocalRelations S K), Nontrivial (U.Labels .univ {a, b}) := by
  obtain ⟨a, b, ha, hb, h⟩ := PLBlobsSanity.exists_isCut_quarters 0 2 ℝ
  refine ⟨a, b, ha, hb, fun R r hr hr' => ?_, _, homotopyRelations K ℝ, (nontrivial_labels_iff
    (by simp) (h ⟨.const _ 0, le_rfl⟩ {a, b} (by simp))).2
      ⟨⟨Subtype.val, continuous_subtype_val⟩, zero_ne_one⟩⟩
  rw [ha, hb]
  exact range_ne_closure_compl_quarters hr hr'

end Homotopy

end PLBlob.PLBlobLabelsSanity

end
