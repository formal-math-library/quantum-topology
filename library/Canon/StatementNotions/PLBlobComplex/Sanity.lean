import Canon.Lemmas.FurtherNotions.BlobSkein.EmbeddedBlobs
import Canon.Lemmas.StatementNotions.PLBlobChain.DegreeZero
import Canon.Lemmas.StatementNotions.PLBlobComplex.Ball
import Canon.Lemmas.StatementNotions.PLBlobComplex.OwnLabels
import Canon.Lemmas.StatementNotions.PLBlobLabels.Whole
import Canon.Lemmas.StatementNotions.PLBlobs.Functions
import Canon.Lemmas.StatementNotions.PLSkeinModule.Classes
import Canon.StatementNotions.PLBlobComplex
import Canon.StatementNotions.PLBlobs.Sanity
import Canon.StatementNotions.PLLocalRelations.Sanity
import Mathlib.Data.Fin.Tuple.Embedding

/-!
# Tests for the blob complex

* The chains of degree `0` are the combinations of fields with the given boundary values.
* Reordering the blobs multiplies by the sign of the permutation.
* The chains are the combinations of diagrams whose blobs are nested or have disjoint interiors.
  There are two blobs that occur in chains, but not in the same diagram of a chain.
  Over a field every configuration of blobs along which a field splits gives a chain that is not
  zero, for instance two opposite quarters of a cube.
* The differential is the alternating sum of any maps that forget a blob.  The boundaries of one
  blob, of two disjoint blobs and of two nested blobs.  If the labels are the restrictions of the
  field, then the differential preserves the field.
* The blob complex of a ball has no homology in positive degrees.  In degree `0` its homology is the
  module of combinations of fields modulo local relations.
* The skein module of any manifold is the quotient of the chains of degree `0` by the boundaries of
  the diagrams with one embedded blob.
* For maps to a space, two maps from a ball are homologous if and only if they are homotopic
  relative to the boundary.
-/

noncomputable section

namespace PLBlob.PLBlobComplexSanity

open Function CategoryTheory Opposite LocalRelations SystemOfFields SignedTuples

universe w

variable {n : ℕ} {S : SystemOfFields (n + 1)} {X : Manifold (n + 1)}

section Differential

variable {K : Type w} [CommRing K] {U : LocalRelations S K} {C : Set (S.Field X.boundary)}
  {x : S.Field X} {v : ∀ b : Blob X, S.Field b.ball →₀ K}

/-- Chains without blobs have no labels. -/
theorem chain_zero (B : Fin 0 ↪ Blob X) : U.chain C B x v = U.chain C .ofIsEmpty x 0 := by
  obtain rfl := Subsingleton.elim B .ofIsEmpty
  exact congrArg (gen (U.labels C) _ subset_rfl) (diagram_congr fun t ht => by simp at ht)

variable (U C) in
/-- The combinations of fields, as chains of degree `0`. -/
def ofFields : (S.Field X →₀ K) →ₗ[K] (U.blobComplex C).X 0 :=
  Finsupp.linearCombination K fun x => U.chain C .ofIsEmpty x 0

variable (U C) in
/-- **The chains of degree `0`** are the combinations of fields with boundary value in `C`. -/
theorem exists_zero_equiv : ∃ e : (U.blobComplex C).X 0 ≃ₗ[K] ({x : S.Field X // S.bd x ∈ C} →₀ K),
    ∀ (B : Fin 0 ↪ Blob X) x v, e (U.chain C B x.1 v) = Finsupp.single x 1 :=
  LocalRelations.exists_zero_equiv U C

variable (U) in
/-- Without boundary values there are no chains. -/
theorem eq_zero_of_empty {m : ℕ} (z : (U.blobComplex (∅ : Set (S.Field X.boundary))).X m) :
    z = 0 :=
  LinearMap.congr_fun (f := .id) (g := 0) (hom_ext (V := U.labels ∅) fun B =>
    LinearMap.congr_fun (f := gen _ B _) (g := 0) (labels_hom_ext fun _ _ h => h.1.2.elim)) z

/-- **Reordering the blobs** multiplies by the sign of the permutation. -/
theorem chain_reorder {m : ℕ} (B : Fin m ↪ Blob X) (σ : Equiv.Perm (Fin m)) :
    U.chain C (reorder B σ) x v = (Equiv.Perm.sign σ : ℤ) • U.chain C B x v := by
  have h : entries (reorder B σ) = entries B := by
    ext b
    simpa using (σ.surjective.exists (p := fun i => B i = b)).symm
  exact (gen_diagram h).symm.trans (gen_reorder (U.labels C) B σ subset_rfl _)

/-- Blobs along which no field splits give no chains. -/
theorem gen_eq_zero {m : ℕ} {B : Fin m ↪ Blob X} (h : ∀ x : S.Field X, ¬S.IsCut (entries B) x)
    (q : (U.labels C).obj (op (entries B))) : gen (U.labels C) B subset_rfl q = 0 :=
  LinearMap.congr_fun (f := gen (U.labels C) B subset_rfl) (g := 0)
    (labels_hom_ext fun x _ hx => (h x hx.1.1).elim) q

/-- **Two blobs of a chain** are nested or have disjoint interiors. -/
theorem le_or_le_or_disjoint {m : ℕ} {B : Fin m ↪ Blob X} {q : (U.labels C).obj (op (entries B))}
    (hq : gen (U.labels C) B subset_rfl q ≠ 0) (i j : Fin m) : B i ≤ B j ∨ B j ≤ B i ∨
      Disjoint (interior (Set.range (B i).map)) (interior (Set.range (B j).map)) := by
  contrapose! hq
  refine gen_eq_zero (fun x hx => ?_) q
  have := PLBlobsSanity.le_or_le_or_disjoint hx (a := B i) (b := B j) (by simp) (by simp)
  tauto

/-- The boundary is the alternating sum of forgetting a blob. -/
theorem d_chain {m : ℕ} (B : Fin (m + 1) ↪ Blob X) (hx : U.IsDiagram C (entries B) x v) :
    (U.blobComplex C).d (m + 1) m (U.chain C B x v) = ∑ i : Fin (m + 1), (-1 : K) ^ (i : ℕ) •
      gen (U.labels C) (forget B i) subset_rfl
        (U.forgetDiagram C (entries (forget B i)) (entries B) (B i) x v) :=
  congr($(complex_d (U.labels C) m) _).trans (boundary_gen_diagram hx)

/-- **The differential** is the alternating sum of any maps that forget a blob. -/
theorem d_gen {m : ℕ} (B : Fin (m + 1) ↪ Blob X)
    {f : ∀ i, U.Labels C (entries B) →ₗ[K] U.Labels C (entries (forget B i))}
    (hf : ∀ i, IsForget (B i) (f i)) (q : U.Labels C (entries B)) :
    (U.blobComplex C).d (m + 1) m (gen (U.labels C) B subset_rfl q) =
      ∑ i : Fin (m + 1), (-1 : K) ^ (i : ℕ) •
        gen (U.labels C) (forget B i) subset_rfl (f i q) := by
  refine congr($(complex_d (U.labels C) m) _).trans <|
    (boundary_gen (U.labels C) B subset_rfl q).trans (Finset.sum_congr rfl fun i _ => congrArg _ ?_)
  have hi := mem_entries_forget B i
  have h : f i = res (U.labels C) (entries_subset _ B) := labels_hom_ext fun x v hx =>
    ((hf i).2.2 x v hx).trans ((isForget_res hi.1 hi.2 _).2.2 x v hx).symm
  exact h ▸ (gen_res (U.labels C) (forget B i) subset_rfl _ q).symm

/-- The label of an innermost blob that is forgotten is glued into the field. -/
theorem gen_forgetDiagram {m : ℕ} {B : Fin m ↪ Blob X} {Q : Finset (Blob X)} {a : Blob X}
    (ha : Minimal (· ∈ Q) a) (h : ∀ i, ¬a < B i) :
    gen (U.labels C) B subset_rfl (U.forgetDiagram C (entries B) Q a x v) =
      (v a).sum fun e c => c • U.chain C B (S.replace a e x) v := by
  have h' : ∀ b, Minimal (· ∈ entries B) b → ¬a < b := fun b hb => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hb.1
    exact h i
  refine (congrArg _ (if_pos ⟨ha, h'⟩)).trans ((map_finsuppSum _ _ _).trans ?_)
  exact Finsupp.sum_congr fun e _ => map_smul _ _ _

/-- **The boundary of one blob** with label `u` and outer field `r` is the glued field `u • r`. -/
theorem d_one (B : Fin 1 ↪ Blob X) (hx : U.IsDiagram C (entries B) x v) :
    (U.blobComplex C).d 1 0 (U.chain C B x v) =
      (v (B 0)).sum fun e c => c • U.chain C (forget B 0) (S.replace (B 0) e x) v := by
  rw [d_chain B hx, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul]
  exact gen_forgetDiagram (minimal_iff_forall_lt.2 ⟨by simp, fun b hb hb' => by simp_all⟩) nofun

/-- **The boundary of two disjoint blobs**. -/
theorem d_disjoint (B : Fin 2 ↪ Blob X) (hx : U.IsDiagram C (entries B) x v) (h : ¬B 0 ≤ B 1)
    (h' : ¬B 1 ≤ B 0) : (U.blobComplex C).d 2 1 (U.chain C B x v) =
      ((v (B 0)).sum fun e c => c • U.chain C (forget B 0) (S.replace (B 0) e x) v) -
        (v (B 1)).sum fun e c => c • U.chain C (forget B 1) (S.replace (B 1) e x) v := by
  have hmin (i) : Minimal (· ∈ entries B) (B i) := by
    refine minimal_iff_forall_lt.2 ⟨by simp, fun b hb hb' => ?_⟩
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hb'
    fin_cases i <;> fin_cases j <;> simp_all [lt_iff_le_not_ge]
  rw [d_chain B hx, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, ← sub_eq_add_neg]
  refine congrArg₂ _ (gen_forgetDiagram (hmin 0) fun i hi => ?_)
    (gen_forgetDiagram (hmin 1) fun i hi => ?_)
  all_goals
    fin_cases i
    simp_all [lt_iff_le_not_ge]

/-- **The boundary of two nested blobs**. -/
theorem d_nested (B : Fin 2 ↪ Blob X) (hx : U.IsDiagram C (entries B) x v) (h : B 0 ≤ B 1)
    {u : ∀ b : Blob X, S.Field b.ball →₀ K}
    (hu : u (B 1) = (v (B 0)).mapDomain fun e => S.restrict (B 1) (S.replace (B 0) e x)) :
    (U.blobComplex C).d 2 1 (U.chain C B x v) =
      U.chain C (forget B 0) x u - U.chain C (forget B 1) x v := by
  have h01 : B 0 < B 1 := h.lt_of_ne fun h => by simpa using B.injective h
  have hmem (i : Fin 2) (t) (ht : t ∈ entries (forget B i)) : t = B (i + 1) := by
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 ht
    fin_cases i <;> fin_cases j <;> rfl
  rw [d_chain B hx, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, ← sub_eq_add_neg]
  refine congrArg₂ _ (congrArg _ ((if_neg fun ha => ?_).trans (diagram_congr fun t ht => ?_)))
    (congrArg _ ((if_neg fun ha => ?_).trans (diagram_congr fun t ht => ?_)))
  · exact ha.2 (B 1) ⟨Finset.mem_map.2 ⟨0, by simp⟩, fun c hc _ => (hmem 0 c hc).ge⟩ h01
  · obtain rfl := hmem 0 t ht.1
    exact (if_pos h01).trans hu.symm
  · exact ha.1.not_lt (by simp) h01
  · obtain rfl := hmem 1 t ht.1
    exact if_neg h01.not_gt

/-- **The field is preserved**: if the labels of the twigs are the restrictions of the field, then
the differential forgets the blobs, one after the other, and keeps the field. -/
theorem d_ownLabels {m : ℕ} (B : Fin (m + 1) ↪ Blob X)
    (hx : U.IsDiagram C (entries B) x (ownLabels K x)) :
    (U.blobComplex C).d (m + 1) m (U.chain C B x (ownLabels K x)) = ∑ i : Fin (m + 1),
      (-1 : K) ^ (i : ℕ) • U.chain C (forget B i) x (ownLabels K x) :=
  (d_chain B hx).trans <| Finset.sum_congr rfl fun i _ => congrArg _ <| congrArg _ <|
    forgetDiagram_ownLabels hx.1.1 (mem_entries_forget B i).2

end Differential

/-! ### Configurations -/

/-- If a field splits along a configuration of blobs, then this gives a chain that is not zero. -/
theorem chain_ne_zero {K : Type w} [Field K] {C : Set (S.Field X.boundary)} {m : ℕ}
    (B : Fin m ↪ Blob X) {x : S.Field X} (hx : S.IsCut (entries B) x) (hC : S.bd x ∈ C) :
    (all S K).chain C B x (ownLabels K x) ≠ 0 :=
  gen_diagram_all_ne_zero hx hC

/-- **Two opposite quarters of a cube**, which meet only where all four quarters do, are the blobs
of a chain that is not zero. -/
theorem exists_quarters_chain_ne_zero (K : Type w) [Field K] {T : Type} [TopologicalSpace T] {k : ℕ}
    (x : (PLFieldsSanity.maps (k + 2) T).Field (cubeManifold (k + 2))) :
    ∃ B : Fin 2 ↪ Blob (cubeManifold (k + 2)),
      Set.range (B 0).map = {p : cube (k + 2) | p.1 0 ≤ 1 / 2 ∧ p.1 1 ≤ 1 / 2} ∧
      Set.range (B 1).map = {p : cube (k + 2) | 1 / 2 ≤ p.1 0 ∧ 1 / 2 ≤ p.1 1} ∧
        (all _ K).chain Set.univ B x (ownLabels K x) ≠ 0 := by
  obtain ⟨a, b, ha, hb, h⟩ := PLBlobsSanity.exists_isCut_quarters k (k + 2) T
  have hab : a ≠ b := by
    rintro rfl
    have := (Set.ext_iff.1 (ha.symm.trans hb) ⟨0, fun _ => le_rfl, fun _ => zero_le_one⟩).1 <| by
      simp
    norm_num at this
  refine ⟨.embFinTwo hab, ha, hb, chain_ne_zero _ (h x _ fun c hc => ?_) (Set.mem_univ _)⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hc
  fin_cases i
  exacts [.inl rfl, .inr rfl]

/-- **Overlapping blobs** give no chains. -/
theorem exists_overlap (k : ℕ) : ∃ (X : Manifold (k + 1)) (a b : Blob X),
    ∀ {S : SystemOfFields (k + 1)} {K : Type w} [CommRing K] (U : LocalRelations S K)
      (C : Set (S.Field X.boundary)) {m : ℕ} (B : Fin m ↪ Blob X) (q : U.Labels C (entries B)),
        a ∈ entries B → b ∈ entries B → gen (U.labels C) B subset_rfl q = 0 := by
  obtain ⟨X, a, b, h⟩ := PLBlobsSanity.exists_forall_not_isCut k
  exact ⟨X, a, b, fun U C _ B q ha hb => gen_eq_zero (fun x => h _ _ x ha hb) q⟩

section

variable {K : Type w} [CommRing K] (U : LocalRelations S K) (C : Set (S.Field X.boundary))

/-- **The chains** are the combinations of diagrams whose blobs are nested or have disjoint
interiors. -/
theorem span_nested_or_disjoint (m : ℕ) : Submodule.span K {z : (U.blobComplex C).X m |
    ∃ (B : Fin m ↪ Blob X) (x : S.Field X) (v : ∀ b : Blob X, S.Field b.ball →₀ K),
      (∀ i j, B i ≤ B j ∨ B j ≤ B i ∨
        Disjoint (interior (Set.range (B i).map)) (interior (Set.range (B j).map))) ∧
      U.chain C B x v = z} = ⊤ := by
  rw [← Submodule.ker_mkQ (Submodule.span K _), LinearMap.ker_eq_top]
  exact chains_hom_ext fun B x v hx => (Submodule.Quotient.mk_eq_zero _).2 <|
    Submodule.subset_span ⟨B, x, v, fun i j =>
      PLBlobsSanity.le_or_le_or_disjoint hx.1.1 (by simp) (by simp), rfl⟩

end

/-- **Overlapping blobs**: there are two blobs that occur in chains, but not in the same diagram of
a chain. -/
theorem exists_overlap_chain (k : ℕ) : ∃ (X : Manifold (k + 1)) (a b : Blob X),
    (∀ c, c = a ∨ c = b → ∀ (K : Type w) [Field K] {T : Type} [Inhabited T]
      (x : (functions (k + 1) T).Field X), ∃ B : Fin 1 ↪ Blob X, B 0 = c ∧
        (all _ K).chain Set.univ B x (ownLabels K x) ≠ 0) ∧
    ∀ {S : SystemOfFields (k + 1)} {K : Type w} [CommRing K] (U : LocalRelations S K)
      (C : Set (S.Field X.boundary)) (m : ℕ), Submodule.span K {z : (U.blobComplex C).X m |
        ∃ (B : Fin m ↪ Blob X) (x : S.Field X) (v : ∀ b : Blob X, S.Field b.ball →₀ K),
          (a ∈ entries B → b ∉ entries B) ∧ U.chain C B x v = z} = ⊤ := by
  obtain ⟨X, a, b, h⟩ := PLBlobsSanity.exists_forall_not_isCut k
  refine ⟨X, a, b, fun c _ K _ T _ x => ?_, fun {S K} _ U C m => ?_⟩
  · obtain ⟨M, g, hM⟩ := c.isPart_map
    obtain ⟨y, hy⟩ := exists_splits_functions g x
    refine ⟨⟨fun _ => c, injective_of_subsingleton _⟩, rfl,
      chain_ne_zero _ ⟨M, g, y, hy, fun d hd => ?_⟩ (Set.mem_univ _)⟩
    obtain ⟨_, -, rfl⟩ := Finset.mem_map.1 hd
    exact hM
  · rw [← Submodule.ker_mkQ (Submodule.span K _), LinearMap.ker_eq_top]
    exact chains_hom_ext fun B x v hx => (Submodule.Quotient.mk_eq_zero _).2 <|
      Submodule.subset_span ⟨B, x, v, fun ha hb => h _ _ x ha hb hx.1.1, rfl⟩

/-- **Overlapping slabs**: the parts `x₀ ≤ 2/3` and `1/3 ≤ x₀` of a cube are blobs that overlap and
are not nested, and no chain has both of them among its blobs. -/
theorem exists_overlapping_slabs (k : ℕ) : ∃ a b : Blob (cubeManifold (k + 1)),
    Set.range a.map = {p : cube (k + 1) | p.1 0 ≤ 2 / 3} ∧
    Set.range b.map = {p : cube (k + 1) | 1 / 3 ≤ p.1 0} ∧
      ∀ {S : SystemOfFields (k + 1)} {K : Type w} [CommRing K] (U : LocalRelations S K)
        (C : Set (S.Field (cubeManifold (k + 1)).boundary)) {m : ℕ}
        (B : Fin m ↪ Blob (cubeManifold (k + 1))) (q : (U.labels C).obj (op (entries B))),
          a ∈ entries B → b ∈ entries B → gen (U.labels C) B subset_rfl q = 0 := by
  let Q := cubePolytope (k + 1)
  let l (c d : ℝ) : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ := c • AffineMap.proj 0 + AffineMap.const ℝ _ d
  have hl (c d x) : l c d x = c * x 0 + d := rfl
  have h1 : ∃ x ∈ Q.carrier, 0 < l (-1) (2 / 3) x := ⟨0, ⟨le_rfl, zero_le_one⟩, by norm_num [hl]⟩
  have h2 : ∃ x ∈ Q.carrier, 0 < l 1 (-(1 / 3)) x := ⟨1, ⟨zero_le_one, le_rfl⟩, by norm_num [hl]⟩
  obtain ⟨f, hf, -⟩ := PLBlobsSanity.exists_polytope_blob Q
  obtain ⟨a, ha⟩ : ∃ a : Blob (cubeManifold (k + 1)),
      Set.range a.map = {p : cube (k + 1) | p.1 0 ≤ 2 / 3} := by
    refine ⟨f ⟨Q.part _ h1, Set.inter_subset_left⟩, (hf _).2.trans (Set.ext fun p => ?_)⟩
    refine (and_iff_right p.2).trans ?_
    show 0 ≤ -1 * p.1 0 + 2 / 3 ↔ p.1 0 ≤ 2 / 3
    constructor <;> intro <;> linarith
  obtain ⟨b, hb⟩ : ∃ b : Blob (cubeManifold (k + 1)),
      Set.range b.map = {p : cube (k + 1) | 1 / 3 ≤ p.1 0} := by
    refine ⟨f ⟨Q.part _ h2, Set.inter_subset_left⟩, (hf _).2.trans (Set.ext fun p => ?_)⟩
    refine (and_iff_right p.2).trans ?_
    show 0 ≤ 1 * p.1 0 + -(1 / 3) ↔ 1 / 3 ≤ p.1 0
    constructor <;> intro <;> linarith
  refine ⟨a, b, ha, hb, fun U C m B q haB hbB => ?_⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 haB
  obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hbB
  by_contra hq
  have hle {c d : Blob (cubeManifold (k + 1))} (h : c ≤ d) : Set.range c.map ⊆ Set.range d.map := by
    obtain ⟨t, -, ht⟩ := h
    exact ht ▸ Set.range_comp_subset_range t d.map
  let p (t : ℝ) (h : t ∈ Set.Icc (0 : ℝ) 1) : cube (k + 1) :=
    ⟨fun _ => t, fun _ => h.1, fun _ => h.2⟩
  obtain h | h | h := le_or_le_or_disjoint hq i j
  · have h' : p 0 (by norm_num) ∈ Set.range (B j).map := hle h (by rw [ha]; norm_num [p])
    rw [hb] at h'
    norm_num [p] at h'
  · have h' : p 1 (by norm_num) ∈ Set.range (B i).map := hle h (by rw [hb]; norm_num [p])
    rw [ha] at h'
    norm_num [p] at h'
  · have hc : Continuous fun x : cube (k + 1) => x.1 0 :=
      (continuous_apply 0).comp continuous_subtype_val
    refine Set.disjoint_left.1 h (?_ : p (1 / 2) (by norm_num) ∈ _) ?_
    · exact mem_interior.2 ⟨{x | x.1 0 < 2 / 3}, ha ▸ fun x (hx : x.1 0 < 2 / 3) => hx.le,
        isOpen_lt hc continuous_const, by norm_num [p]⟩
    · exact mem_interior.2 ⟨{x | 1 / 3 < x.1 0}, hb ▸ fun x (hx : 1 / 3 < x.1 0) => hx.le,
        isOpen_lt continuous_const hc, by norm_num [p]⟩

/-- **The blob complex of a ball** has no homology in positive degrees. -/
theorem exactAt_of_isBall {K : Type w} [Field K] (U : LocalRelations S K) (hX : X.IsBall)
    (C : Set (S.Field X.boundary)) (m : ℕ) : (U.blobComplex C).ExactAt (m + 1) :=
  LocalRelations.exactAt_of_isBall U hX C m

theorem restrict_whole {D : Blob X} {e : D.ball.Homeo X} (he : ⇑e = D.map) (x : S.Field X) :
    S.restrict D x = S.map e.symm x :=
  restrict_eq (he ▸ S.restricts_map_symm e.symm x)

theorem map_restrict_whole {D : Blob X} {e : D.ball.Homeo X} (he : ⇑e = D.map) (x : S.Field X) :
    S.map e (S.restrict D x) = x := by
  rw [restrict_whole he, ← S.map_trans, show e.symm.trans e = .refl _ from
    PLHomeo.ext fun p => e.apply_symm_apply p, S.map_refl]

/-- **The local relations on a ball** are the boundaries: the homology of degree `0` consists of the
combinations of fields modulo local relations. -/
theorem range_d_of_isBall {K : Type w} [CommRing K] (U : LocalRelations S K) (hX : X.IsBall)
    (c : S.Field X.boundary) : LinearMap.range ((U.blobComplex {c}).d 1 0).hom =
      (U.rel X hX c).map (ofFields U {c}) := by
  classical
  obtain ⟨D, e, he⟩ := Blob.exists_whole hX
  refine le_antisymm ?_ (Submodule.map_le_iff_le_comap.2 fun u hu => ?_)
  · set N := (U.rel X hX c).map (ofFields U {c})
    rintro _ ⟨z, rfl⟩
    refine (Submodule.Quotient.mk_eq_zero N).1 <| LinearMap.congr_fun
      (f := N.mkQ ∘ₗ ((U.blobComplex {c}).d 1 0).hom) (g := 0)
      (hom_ext (V := U.labels {c}) fun B => LinearMap.congr_fun
        (f := (N.mkQ ∘ₗ ((U.blobComplex {c}).d 1 0).hom) ∘ₗ gen _ B _) (g := 0)
        (labels_hom_ext fun x v hx => (Submodule.Quotient.mk_eq_zero N).2 ?_)) z
    refine (congrArg (· ∈ N) (d_one B hx)).mpr
      ⟨(v (B 0)).mapDomain fun f => S.replace (B 0) f x, ?_, ?_⟩
    · have hD (b) (hb : b ∈ insert D (entries B)) : b = D ∨ b = B 0 := by
        refine (Finset.mem_insert.1 hb).imp_right fun hb => ?_
        obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hb
        exact congrArg B (Subsingleton.elim i 0)
      have hB : B 0 ∈ entries B := Finset.mem_map_of_mem B (Finset.mem_univ 0)
      have hmin : Minimal (· ∈ insert D (entries B)) (B 0) := ⟨Finset.mem_insert_of_mem hB,
        fun b hb _ => (hD b hb).elim (fun h => h ▸ Blob.le_whole he _) (·.ge)⟩
      have hmin' : Minimal (· ∈ entries B) (B 0) :=
        ⟨hB, fun b hb h => hmin.2 (Finset.mem_insert_of_mem hb) h⟩
      have h := Submodule.mem_map_of_mem (f := Finsupp.lmapDomain K K (S.map e)) <|
        U.mapDomain_mem_relOn (hx.1.1.of_whole he fun b => Finset.mem_insert.1) hmin
          (Finset.mem_insert_self _ _) (Blob.le_whole he _) (hx.2 _ hmin')
      have h' := (U.map_rel D.isBall_ball hX e _).le h
      rw [← S.bd_map, map_restrict_whole he, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp,
        hx.1.2] at h'
      simpa only [SetLike.mem_coe, comp_def, map_restrict_whole he] using h'
    · rw [ofFields, Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply]
      exact Finsupp.sum_congr fun f _ => congrArg _ (chain_zero _).symm
  · obtain h | ⟨x, hx⟩ := u.support.eq_empty_or_nonempty
    · rw [Finsupp.support_eq_empty.1 h]
      exact zero_mem _
    have hxc : S.bd x = c := U.bd_eq_of_mem hu x hx
    let B : Fin 1 ↪ Blob X := ⟨fun _ => D, fun _ _ _ => Subsingleton.elim _ _⟩
    have hD (b) (hb : b ∈ entries B) : b = D := by
      obtain ⟨_, -, rfl⟩ := Finset.mem_map.1 hb
      rfl
    have hDmin : Minimal (· ∈ entries B) D :=
      ⟨Finset.mem_map_of_mem B (Finset.mem_univ 0), fun b hb _ => (hD b hb).ge⟩
    let v := update (0 : ∀ b : Blob X, S.Field b.ball →₀ K) D (u.mapDomain (S.map e.symm))
    have hB : IsDiagram U {c} (entries B) x v := by
      refine ⟨⟨(isDiagram_empty (U := U) (C := {c}) (v := v) rfl hxc).1.1.of_whole he fun b hb =>
        .inl (hD b hb), hxc⟩, fun t ht => ?_⟩
      obtain rfl := hD t ht.1
      have h := U.map_rel hX t.isBall_ball e.symm c
      rw [← hxc, ← S.bd_map, ← restrict_whole he] at h
      have hv : v t = u.mapDomain (S.map e.symm) := update_self ..
      exact hv ▸ h.le (Submodule.mem_map_of_mem (hxc ▸ hu))
    refine ⟨U.chain {c} B x v, (d_one B hB).trans ?_⟩
    have hrep (y) (hy : y ∈ u.support) : S.replace D (S.map e.symm y) x = y := by
      refine S.map_injective e.symm ?_
      rw [← restrict_whole he, hB.1.1.restrict_replace_self hDmin]
      rw [restrict_whole he, S.bd_map, S.bd_map, U.bd_eq_of_mem hu y hy, hxc]
    have hv : v (B 0) = u.mapDomain (S.map e.symm) := update_self ..
    rw [hv, Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul])]
    refine (Finsupp.sum_congr fun y hy => ?_).trans (Finsupp.linearCombination_apply ..).symm
    exact congrArg _ ((chain_zero _).trans (congrArg (U.chain {c} .ofIsEmpty · 0) (hrep y hy)))

/-- **The skein module of any manifold** is the quotient of the chains of degree `0` by the
boundaries of the diagrams with one embedded blob. -/
theorem ker_toSkeinModule {K : Type w} [CommRing K] (U : LocalRelations S K)
    (c : S.Field X.boundary) : Surjective (U.toSkeinModule c) ∧
      LinearMap.ker (U.toSkeinModule c).hom = .span K {z | ∃ (B : Fin 1 ↪ Blob X)
        (x : {x : S.Field X // S.bd x = c}) (v : ∀ b : Blob X, S.Field b.ball →₀ K)
        (R M : Manifold (n + 1)) (i : (B 0).ball → M) (j : R → M) (g : Gluing M X) (r : S.Field R),
          U.IsDiagram {c} (entries B) x.1 v ∧ Manifold.IsSum i j ∧ g.proj ∘ i = (B 0).map ∧
          Function.Injective (B 0).map ∧ Function.Injective (g.proj ∘ j) ∧
          S.Restricts (g.proj ∘ j) x.1 r ∧
          (U.blobComplex {c}).d 1 0 (U.chain {c} B x.1 v) = z} :=
  ⟨(Submodule.mkQ_surjective _).comp (LinearEquiv.surjective _), U.ker_toSkeinModule c⟩

/-- Fields are independent in degree `0`. -/
theorem ofFields_injOn {K : Type w} [CommRing K] (U : LocalRelations S K)
    (C : Set (S.Field X.boundary)) :
    Set.InjOn (ofFields U C) (Finsupp.supported K K {x | S.bd x ∈ C}) := by
  obtain ⟨e, he⟩ := exists_zero_equiv U C
  have h : (e : _ →ₗ[K] _) ∘ₗ ofFields U C ∘ₗ Finsupp.lmapDomain K K Subtype.val = .id :=
    Finsupp.lhom_ext' fun x => LinearMap.ext_ring <| by
      refine (congrArg (e ∘ ofFields U C) Finsupp.mapDomain_single).trans ?_
      exact (congrArg e ((Finsupp.linearCombination_single ..).trans (one_smul ..))).trans (he ..)
  have key (u) (hu : u ∈ Finsupp.supported K K {x | S.bd x ∈ C}) :
      u = (u.comapDomain Subtype.val Subtype.val_injective.injOn :
        {x : S.Field X // S.bd x ∈ C} →₀ K).mapDomain Subtype.val :=
    (Finsupp.mapDomain_comapDomain _ Subtype.val_injective _ fun x hx => ⟨⟨x, hu hx⟩, rfl⟩).symm
  intro u hu u' hu' huu'
  rw [key u hu, key u' hu'] at huu' ⊢
  exact congrArg _ ((LinearMap.congr_fun h _).symm.trans
    ((congrArg e huu').trans (LinearMap.congr_fun h _)))

/-- **Boundaries on a ball** vanish in its skein module. -/
theorem d_toSkeinModule_of_isBall {K : Type w} [CommRing K] (U : LocalRelations S K)
    (hX : X.IsBall) (c : S.Field X.boundary) :
    (U.blobComplex {c}).d 1 0 ≫ U.toSkeinModule c = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
  obtain ⟨u, hu, hz⟩ := (range_d_of_isBall U hX c).le ⟨z, rfl⟩
  obtain ⟨u, rfl⟩ : ∃ u' : {x : S.Field X // S.bd x = c} →₀ K, u'.mapDomain Subtype.val = u :=
    ⟨_, Finsupp.mapDomain_comapDomain _ Subtype.val_injective _ fun x hx =>
      ⟨⟨x, U.bd_eq_of_mem hu x hx⟩, rfl⟩⟩
  have h : U.fieldChains c u = (U.blobComplex {c}).d 1 0 z :=
    (Finsupp.linearCombination_mapDomain K Subtype.val u).symm.trans hz
  exact (congrArg (U.toSkeinModule c) h.symm).trans ((toSkeinModule_fieldChains u).trans
    ((Submodule.Quotient.mk_eq_zero _).2 (relations_eq_comap U hX ▸ hu)))

/-- **Maps to a space**: two maps from a ball with the same boundary value are homologous if and
only if they are homotopic relative to the boundary. -/
theorem homologous_iff {K : Type w} [CommRing K] [Nontrivial K] {T : Type} [TopologicalSpace T]
    (hX : X.IsBall) {x y : (PLFieldsSanity.maps (n + 1) T).Field X}
    (h : (PLFieldsSanity.maps (n + 1) T).bd x = (PLFieldsSanity.maps (n + 1) T).bd y) :
    let U := PLLocalRelationsSanity.homotopyRelations (n := n) K T
    let C := {(PLFieldsSanity.maps (n + 1) T).bd x}
    U.chain C .ofIsEmpty x 0 - U.chain C .ofIsEmpty y 0 ∈
        LinearMap.range ((U.blobComplex C).d 1 0).hom ↔
      x.1.HomotopicRel y.1 (Set.range X.incl) := by
  intro U C
  have hx (z) (hz : (PLFieldsSanity.maps (n + 1) T).bd z ∈ C) : Finsupp.single z (1 : K) ∈
      Finsupp.supported K K {x | (PLFieldsSanity.maps (n + 1) T).bd x ∈ C} :=
    Finsupp.single_mem_supported K _ hz
  have h' : U.chain C .ofIsEmpty x 0 - U.chain C .ofIsEmpty y 0 =
      ofFields U C (Finsupp.single x 1 - Finsupp.single y 1) := by
    simp [ofFields]
  rw [← PLLocalRelationsSanity.sub_mem_iff (K := K) hX, h', range_d_of_isBall U hX]
  refine ⟨fun ⟨u, hu, hu'⟩ => ?_, Submodule.mem_map_of_mem⟩
  rwa [← ofFields_injOn U C (fun z hz => U.bd_eq_of_mem hu z hz) (sub_mem (hx x rfl) (hx y h.symm))
    hu']

end PLBlob.PLBlobComplexSanity

end
