import Canon.Lemmas.StatementNotions.ChainPairing.Homologous
import Canon.Lemmas.StatementNotions.PLBlobChain.Fields
import Canon.Lemmas.StatementNotions.PLBlobChain.LabelledPoints
import Canon.Lemmas.StatementNotions.PLBlobChain.UnionIso
import Canon.Lemmas.StatementNotions.PLBlobMaps.Functoriality
import Canon.Lemmas.StatementNotions.PLBlobs.Functions
import Canon.Lemmas.StatementNotions.PLBlobs.Nested
import Canon.Lemmas.StatementNotions.PLManifold.CrossingSquares
import Canon.StatementNotions.PLBlobChain
import Canon.StatementNotions.PLBlobComplex.Sanity
import Mathlib.Algebra.Homology.HomotopyCategory

/-!
# Tests for blob diagrams as chains

* Blob diagrams span the chains.  They are linear in the labels of the twigs, do not change with the
  field inside a twig, and change by the sign of the permutation if the blobs are reordered.  Over a
  field, a blob diagram is not zero if no label of a twig is.
* The boundaries of diagrams with two disjoint or nested blobs, and of fields with blobs, which have
  different faces.
* The blobs of a diagram are nested or have disjoint interiors, and their union depends only on the
  chain.  Examples are nested slabs of a cube, an interval with its ends glued, and two opposite
  quarters of a square, although the rest of the square is no manifold.  Labelled points with a
  point on the boundary of a blob form no diagram.
* Blob diagrams on a disjoint union are pairs of blob diagrams.
* The chain maps given by fields: different fields give different maps, and the boundary of a blob
  diagram with one blob is the combination of fields that its label gives.  Fields are glued and
  united.
* The homotopy classes of chain maps from the unit are the combinations of fields modulo the local
  relations on blobs, which on a ball gives the skein module.  Maps from a ball to a space give
  homotopic chain maps if and only if they are homotopic, and labelled points on a circle if and
  only if the products of their labels agree.
-/

noncomputable section

namespace PLBlob.PLBlobChainSanity

open Function CategoryTheory MonoidalCategory ChainFactorization FieldTheoryResults.BlobAction
open LocalRelations PLFieldsSanity PLManifoldSanity SignedTuples SystemOfFields

universe w

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [CommRing K] {U : LocalRelations S K}
  {X : Manifold (n + 1)} {C : Set (S.Field X.boundary)}

/-! ### Blob diagrams -/

section Diagrams

variable {m : ℕ} {B : Fin m ↪ Blob X} {x : S.Field X} {v : ∀ b : Blob X, S.Field b.ball →₀ K}

variable (U C m) in
/-- Blob diagrams **span** the chains. -/
theorem span_chain : Submodule.span K {z : (U.blobComplex C).X m | ∃ B x v,
    U.IsDiagram C (entries B) x v ∧ U.chain C B x v = z} = ⊤ := by
  rw [← Submodule.ker_mkQ (Submodule.span K _), LinearMap.ker_eq_top]
  exact chains_hom_ext fun B x v hx =>
    (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨B, x, v, hx, rfl⟩)

/-- Reordering the blobs gives the sign of the permutation. -/
theorem chain_reorder (σ : Equiv.Perm (Fin m)) :
    U.chain C (σ.toEmbedding.trans B) x v = (Equiv.Perm.sign σ : ℤ) • U.chain C B x v :=
  PLBlobComplexSanity.chain_reorder B σ

/-- The field inside a twig does not count. -/
theorem chain_replace (hx : U.IsDiagram C (entries B) x v) {t : Blob X}
    (ht : Minimal (· ∈ entries B) t) (e : S.Field t.ball) :
    U.chain C B (S.replace t e x) v = U.chain C B x v :=
  congrArg (gen (U.labels C) B subset_rfl) (diagram_replace hx ht e)

open Classical in
/-- Blob diagrams are linear in the labels of the twigs. -/
theorem chain_update_add (hx : U.IsDiagram C (entries B) x v) {t : Blob X}
    (ht : Minimal (· ∈ entries B) t) {u u' : S.Field t.ball →₀ K} (hu : u ∈ U.relOn t x)
    (hu' : u' ∈ U.relOn t x) (c : K) : U.chain C B x (update v t (c • u + u')) =
      c • U.chain C B x (update v t u) + U.chain C B x (update v t u') := by
  obtain ⟨f, hf⟩ := exists_linearMap hx ht
  let g : U.relOn t x →ₗ[K] (U.blobComplex C).X m := gen (U.labels C) B subset_rfl ∘ₗ f
  have hg (u) : g u = U.chain C B x (update v t u) :=
    congrArg (gen (U.labels C) B subset_rfl) (hf u)
  have := map_add g (c • ⟨u, hu⟩) ⟨u', hu'⟩
  rwa [map_smul, hg, hg, hg] at this

/-- **The boundary of two disjoint blobs**: each of them is forgotten. -/
theorem d_chain_disjoint {B : Fin 2 ↪ Blob X} (hx : U.IsDiagram C (entries B) x v) (h : ¬B 0 ≤ B 1)
    (h' : ¬B 1 ≤ B 0) : (U.blobComplex C).d 2 1 (U.chain C B x v) =
      ((v (B 0)).sum fun e c => c • U.chain C (forget B 0) (S.replace (B 0) e x) v) -
        (v (B 1)).sum fun e c => c • U.chain C (forget B 1) (S.replace (B 1) e x) v :=
  PLBlobComplexSanity.d_disjoint B hx h h'

/-- **The boundary of two nested blobs**: if the inner blob is forgotten, then the outer one gets
the glued label `u`, and if the outer blob is forgotten, then the inner one keeps its label. -/
theorem d_chain_nested {B : Fin 2 ↪ Blob X} (hx : U.IsDiagram C (entries B) x v) (h : B 0 ≤ B 1)
    {u : ∀ b : Blob X, S.Field b.ball →₀ K}
    (hu : u (B 1) = (v (B 0)).mapDomain fun e => S.restrict (B 1) (S.replace (B 0) e x)) :
    (U.blobComplex C).d 2 1 (U.chain C B x v) =
      U.chain C (forget B 0) x u - U.chain C (forget B 1) x v :=
  PLBlobComplexSanity.d_nested B hx h hu

/-- **The boundary of a field with blobs**: if the labels are the restrictions of the field, then
the blobs are forgotten, one after the other, and the field is preserved. -/
theorem d_chain_ownLabels {B : Fin (m + 1) ↪ Blob X}
    (hx : U.IsDiagram C (entries B) x (ownLabels K x)) :
    (U.blobComplex C).d (m + 1) m (U.chain C B x (ownLabels K x)) = ∑ i : Fin (m + 1),
      (-1 : K) ^ (i : ℕ) • U.chain C (forget B i) x (ownLabels K x) :=
  PLBlobComplexSanity.d_ownLabels B hx

/-- **The faces** of a field with `m + 1` blobs, which are obtained by forgetting a blob, are
different, like those of a simplex. -/
theorem chain_forget_injective {K : Type w} [Field K] {B : Fin (m + 1) ↪ Blob X}
    (hx : S.IsCut (entries B) x) (hC : S.bd x ∈ C) :
    Function.Injective fun i => (all S K).chain C (forget B i) x (ownLabels K x) := fun i j h => by
  by_contra hij
  refine PLBlobComplexSanity.chain_ne_zero _ (hx.mono (entries_subset _ B)) hC
    (gen_eq_zero_of_entries_ne (fun he => (mem_entries_forget B j).1 (he ▸ ?_)) h)
  have hj := ((mem_entries_forget B i).2 _).1 (Finset.mem_map_of_mem B (Finset.mem_univ j))
  exact hj.resolve_left fun h => hij (B.injective h).symm

/-- **Two blobs of a diagram** that is not zero are nested or have disjoint interiors. -/
theorem le_or_le_or_disjoint (hx : U.chain C B x v ≠ 0) (i j : Fin m) : B i ≤ B j ∨ B j ≤ B i ∨
    Disjoint (interior (Set.range (B i).map)) (interior (Set.range (B j).map)) :=
  PLBlobComplexSanity.le_or_le_or_disjoint hx i j

/-- **The support** of a blob diagram that is not zero, which is the union of the blobs, depends
only on the chain. -/
theorem iUnion_range_eq {B' : Fin m ↪ Blob X} {x' : S.Field X}
    {v' : ∀ b : Blob X, S.Field b.ball →₀ K} (hx : U.chain C B x v ≠ 0)
    (h : U.chain C B x v = U.chain C B' x' v') :
    ⋃ i, Set.range (B i).map = ⋃ i, Set.range (B' i).map := by
  have hB : entries B = entries B' := by_contra fun h' => hx (gen_eq_zero_of_entries_ne h' h)
  have key (B : Fin m ↪ Blob X) : ⋃ i, Set.range (B i).map = ⋃ b ∈ entries B, Set.range b.map := by
    simp
  rw [key, key, hB]

/-- **Only blob diagrams count**: if the chain is not zero, then the field splits along the blobs and
has its boundary value in `C`, and the labels of the twigs are local relations with its boundary
values. -/
theorem isDiagram_of_chain_ne_zero (hx : U.chain C B x v ≠ 0) : (S.IsCut (entries B) x ∧
    S.bd x ∈ C) ∧ ∀ t, Minimal (· ∈ entries B) t → v t ∈ U.relOn t x :=
  by_contra fun h => hx ((congrArg _ (diagram_eq_zero h)).trans (map_zero _))

/-- Over a field, a blob diagram is **not zero** if the labels of the twigs contain its field. -/
theorem chain_ne_zero {K : Type w} [Field K] {U : LocalRelations S K}
    {v : ∀ b : Blob X, S.Field b.ball →₀ K} (hx : U.IsDiagram C (entries B) x v)
    (hv : ∀ t, Minimal (· ∈ entries B) t → v t (S.restrict t x) ≠ 0) : U.chain C B x v ≠ 0 :=
  gen_diagram_ne_zero hx hv

end Diagrams

/-- **Labelled points** with a point on the boundary of a blob form no diagram with this blob. -/
theorem chain_eq_zero_of_point {A : Type} [One A] {U : LocalRelations (points (n + 1) A) K}
    {C : Set ((points (n + 1) A).Field X.boundary)} {m : ℕ} {B : Fin m ↪ Blob X}
    {x : (points (n + 1) A).Field X} {v} {i : Fin m} {y : (B i).ball.boundary}
    (hy : x.1 ((B i).map ((B i).ball.incl y)) ≠ 1) : U.chain C B x v = 0 :=
  by_contra fun h => PLBlobsSanity.not_isCut hy <| (isDiagram_of_chain_ne_zero h).1.1.mono <|
    Finset.singleton_subset_iff.2 (Finset.mem_map_of_mem B (Finset.mem_univ i))

/-! ### Configurations -/

section Configurations

variable (K : Type w) [Field K] {T : Type} [Inhabited T]

/-- If the blobs are parts of one gluing decomposition, then functions give diagrams. -/
theorem chain_functions_ne_zero {m : ℕ} {X M : Manifold (n + 1)} (h : GluingSequence M X)
    {B : Fin m ↪ Blob X} (hB : ∀ i, h.HasPart (B i).map) (x : (functions (n + 1) T).Field X) :
    (all _ K).chain Set.univ B x (ownLabels K x) ≠ 0 := by
  obtain ⟨y, hy⟩ := exists_splits_functions h x
  refine PLBlobComplexSanity.chain_ne_zero B ⟨M, h, y, hy, fun b hb => ?_⟩ (Set.mem_univ _)
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hb
  exact hB i

/-- **Nested blobs** are the blobs of a diagram that is not zero. -/
theorem chain_ne_zero_of_monotone {m : ℕ} {X : Manifold (n + 1)} {B : Fin m ↪ Blob X}
    (hB : Monotone B) (x : (functions (n + 1) T).Field X) :
    (all _ K).chain Set.univ B x (ownLabels K x) ≠ 0 := by
  obtain ⟨M, h, hM⟩ := exists_hasPart_of_isChain (entries B) fun a ha b hb _ => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 ha
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hb
    exact (le_total i j).imp (hB ·) (hB ·)
  exact chain_functions_ne_zero K h (fun i => hM _ (Finset.mem_map_of_mem B (Finset.mem_univ i))) x

/-- **Nested slabs**: the parts `x₀ ≤ 1/m`, `x₀ ≤ 2/m`, …, `x₀ ≤ 1` of a cube, whose boundaries
overlap, are the blobs of a diagram that is not zero. -/
theorem exists_slabs_chain_ne_zero (k m : ℕ)
    (x : (functions (k + 1) T).Field (cubeManifold (k + 1))) :
    ∃ B : Fin m ↪ Blob (cubeManifold (k + 1)), Monotone B ∧
      (∀ i, Set.range (B i).map = {p : cube (k + 1) | p.1 0 ≤ ((i : ℕ) + 1) / m}) ∧
        (all _ K).chain Set.univ B x (ownLabels K x) ≠ 0 := by
  obtain ⟨f, hf, hle⟩ := PLBlobsSanity.exists_polytope_blob (cubePolytope (k + 1))
  let c (i : Fin m) : ℝ := ((i : ℕ) + 1) / m
  have hm (i : Fin m) : (0 : ℝ) < m := Nat.cast_pos.2 i.pos
  have hc : StrictMono c := fun i j h => by
    have := hm i
    have : (i : ℝ) < j := Nat.cast_lt.2 h
    simp only [c]
    gcongr
  let l (i : Fin m) : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ := .const ℝ _ (c i) - .proj 0
  have hl (i p) : 0 ≤ l i p ↔ p 0 ≤ c i := sub_nonneg
  have h (i) : ∃ p ∈ (cubePolytope (k + 1)).carrier, 0 < l i p :=
    ⟨0, ⟨le_rfl, zero_le_one⟩, sub_pos.2 (div_pos (Nat.cast_add_one_pos i) (hm i))⟩
  let P (i) := (⟨(cubePolytope (k + 1)).part (l i) (h i), Set.inter_subset_left⟩ :
    {P : Polytope (k + 1) (k + 1) // P.carrier ⊆ (cubePolytope (k + 1)).carrier})
  have hP (i j) : f (P i) ≤ f (P j) ↔ i ≤ j := by
    rw [hle, ← hc.le_iff_le]
    refine ⟨fun hij => ?_, fun hij p hp => ⟨hp.1, (hl j p).2 (((hl i p).1 hp.2).trans hij)⟩⟩
    have h1 : c i ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast i.2) (hm i).le
    have h0 : 0 ≤ c i := by positivity
    exact (hl j fun _ => c i).1 (hij ⟨⟨fun _ => h0, fun _ => h1⟩, (hl i _).2 le_rfl⟩).2
  refine ⟨⟨fun i => f (P i), fun i j hij => ((hP i j).1 hij.le).antisymm ((hP j i).1 hij.ge)⟩,
    fun i j => (hP i j).2, fun i => (hf (P i)).2.trans (Set.ext fun p => ?_),
    chain_ne_zero_of_monotone K (fun i j => (hP i j).2) x⟩
  exact (and_iff_right p.2).trans (hl i p.1)

/-- **Blobs need not be embedded**: an interval with its ends glued, which covers a circle, is the
blob of a diagram that is not zero. -/
theorem exists_circle_chain_ne_zero (x : (functions 1 T).Field (cubeManifold 2).boundary) :
    ∃ B : Fin 1 ↪ Blob (cubeManifold 2).boundary, Surjective (B 0).map ∧
      ¬Function.Injective (B 0).map ∧ (all _ K).chain Set.univ B x (ownLabels K x) ≠ 0 := by
  obtain ⟨b, hb, hb'⟩ := PLBlobsSanity.exists_not_injective_map
  obtain ⟨M, h, hM⟩ := b.isPart_map
  exact ⟨⟨fun _ => b, injective_of_subsingleton _⟩, hb, hb',
    chain_functions_ne_zero K h (fun _ => hM) x⟩

/-- **Two opposite quarters of a cube**, which meet only where all four quarters do, are the blobs
of a diagram that is not zero. -/
theorem exists_quarters_chain_ne_zero {T : Type} [TopologicalSpace T] {k : ℕ}
    (x : (maps (k + 2) T).Field (cubeManifold (k + 2))) :
    ∃ B : Fin 2 ↪ Blob (cubeManifold (k + 2)),
      Set.range (B 0).map = {p : cube (k + 2) | p.1 0 ≤ 1 / 2 ∧ p.1 1 ≤ 1 / 2} ∧
      Set.range (B 1).map = {p : cube (k + 2) | 1 / 2 ≤ p.1 0 ∧ 1 / 2 ≤ p.1 1} ∧
        (all _ K).chain Set.univ B x (ownLabels K x) ≠ 0 :=
  PLBlobComplexSanity.exists_quarters_chain_ne_zero K x

/-- **The rest need not be a manifold**: two opposite quarters of a square are the blobs of a
diagram that is not zero, but no manifold is embedded in the square onto the rest, which consists of
two squares that meet in a point. -/
theorem exists_square_chain_ne_zero (x : (functions 2 T).Field (cubeManifold 2)) :
    ∃ B : Fin 2 ↪ Blob (cubeManifold 2),
      Set.range (B 0).map = {p : cube 2 | p.1 0 ≤ 1 / 2 ∧ p.1 1 ≤ 1 / 2} ∧
      Set.range (B 1).map = {p : cube 2 | 1 / 2 ≤ p.1 0 ∧ 1 / 2 ≤ p.1 1} ∧
      (∀ (R : Manifold 2) (r : R → cubeManifold 2), Continuous r → Function.Injective r →
        Set.range r ≠ closure (⋃ i, Set.range (B i).map)ᶜ) ∧
      (all _ K).chain Set.univ B x (ownLabels K x) ≠ 0 := by
  obtain ⟨a, b, ha, hb, h⟩ := PLBlobsSanity.exists_isCut_quarters 0 2 Unit
  have hab : a ≠ b := by
    rintro rfl
    have := (Set.ext_iff.1 (ha.symm.trans hb) ⟨0, fun _ => le_rfl, fun _ => zero_le_one⟩).1 <| by
      simp
    norm_num at this
  classical
  obtain ⟨M, h, -, -, hM⟩ := h ⟨.const _ (), le_rfl⟩ {a, b} (by simp)
  refine ⟨.embFinTwo hab, ha, hb, fun R r hr hr' => ?_, chain_functions_ne_zero K h (fun i => ?_) x⟩
  · convert range_ne_closure_compl_quarters hr hr' using 3
    refine Set.ext fun p => Set.mem_iUnion.trans (Fin.exists_fin_two.trans ?_)
    exact or_congr (Set.ext_iff.1 ha p) (Set.ext_iff.1 hb p)
  · fin_cases i
    exacts [hM a (by simp), hM b (by simp)]

end Configurations

/-! ### Disjoint unions -/

variable (U) in
/-- **Blob diagrams on a disjoint union** are pairs of blob diagrams: the blob complex with all
boundary values is the tensor product.  A pair becomes the diagram with the union of the fields, and
with the blobs of the first diagram followed by those of the second. -/
theorem exists_iso_union {Y Z : Manifold (n + 1)} {i : X → Z} {j : Y → Z} (h : Manifold.IsSum i j) :
    ∃ e : U.blobComplex .univ ⊗ U.blobComplex .univ ≅ U.blobComplex .univ,
      ∀ (p q : ℕ) (B : Fin p ↪ Blob X) (B' : Fin q ↪ Blob Y) x v y u,
        U.IsDiagram .univ (entries B) x v → U.IsDiagram .univ (entries B') y u →
          ∃ (A : Fin (p + q) ↪ Blob Z) (z : S.Field Z) (w : ∀ b : Blob Z, S.Field b.ball →₀ K),
            S.Restricts i z x ∧ S.Restricts j z y ∧ S.IsImage i B v (A ∘ Fin.castAdd q) w ∧
              S.IsImage j B' u (A ∘ Fin.natAdd p) w ∧
                pairing e.hom rfl (U.chain .univ B x v) (U.chain .univ B' y u) =
                  U.chain .univ A z w := by
  let f : U.blobComplex .univ ⊗ U.blobComplex .univ ⟶ U.blobComplex .univ :=
    U.sum h fun _ _ _ _ _ _ _ => Set.mem_univ _
  have hs : IsSumMap i j f := U.isSumMap_sum h _
  have := hs.isIso fun _ _ _ _ _ => by simp
  refine ⟨asIso f, fun p q B B' x v y u hx hy => ?_⟩
  obtain ⟨A, z, w, ⟨hxz, hyz, -⟩, ⟨hB, hB'⟩, e⟩ := hs.2 p q B B' x v y u hx hy
  exact ⟨A, z, w, hxz, hyz, hB, hB', e⟩

/-! ### Fields -/

/-- Different fields give different chain maps. -/
theorem ofField_injOn [Nontrivial K] : {x | S.bd x ∈ C}.InjOn (U.ofField C) :=
  LocalRelations.ofField_injOn

/-- A field gives a chain map that is not zero, if its boundary value is in `C`. -/
theorem ofField_eq_zero_iff [Nontrivial K] {x : S.Field X} : U.ofField C x = 0 ↔ S.bd x ∉ C :=
  LocalRelations.ofField_eq_zero_iff

/-- **The boundary of one blob** is the combination of the fields that its label gives. -/
theorem unitHom_d_chain {B : Fin 1 ↪ Blob X} {x : S.Field X} {v : ∀ b : Blob X, S.Field b.ball →₀ K}
    (hx : U.IsDiagram C (entries B) x v) : unitHom ((U.blobComplex C).d 1 0 (U.chain C B x v)) =
      (v (B 0)).sum fun e c => c • U.ofField C (S.replace (B 0) e x) := by
  rw [PLBlobComplexSanity.d_one B hx, StatementNotions.ChainPairing.unitHom_sum]
  exact Finsupp.sum_congr fun e _ => congrArg _ (congrArg _ (PLBlobComplexSanity.chain_zero _))

/-- **Gluing**: the gluing map takes the chain map of a field to that of the glued field. -/
theorem ofField_comp_glue {Z : Manifold (n + 1)} {g : Gluing X Z} {C' : Set (S.Field Z.boundary)}
    (h : ∀ c ∈ C, ∃ c' ∈ C', S.GluesTo g c c') {x : S.Field X} (hx : S.bd x ∈ C) {z : S.Field Z}
    (hz : S.Restricts g.proj z x) : U.ofField C x ≫ U.glue g h = U.ofField C' z :=
  ofField_comp_push _ hx hz

/-- **The homotopy classes** of chain maps from the unit are the combinations of fields modulo the
local relations on blobs.  These contain the relations of the skein module, and on a ball they are
these relations. -/
theorem exists_homotopyClass_hom (U : LocalRelations S K) (c : S.Field X.boundary) :
    let F := HomotopyCategory.quotient (ModuleCat.{w} K) (.down ℕ)
    ∃ f : ({x : S.Field X // S.bd x = c} →₀ K) →ₗ[K] (F.obj (𝟙_ _) ⟶ F.obj (U.blobComplex {c})),
      Surjective f ∧ (∀ x, f (.single x 1) = F.map (U.ofField {c} x.1)) ∧
      LinearMap.ker f = .span K {u | ∃ (q : Blob X) (x : {x : S.Field X // S.bd x = c}),
        S.IsCut {q} x.1 ∧ ∃ v ∈ U.relOn q x.1,
          u.mapDomain (↑) = v.mapDomain fun e => S.replace q e x.1} ∧
      U.relations c ≤ LinearMap.ker f ∧ (X.IsBall → LinearMap.ker f = U.relations c) := by
  classical
  intro F
  let φ : ({x : S.Field X // S.bd x = c} →₀ K) →ₗ[K] (F.obj (𝟙_ _) ⟶ F.obj (U.blobComplex {c})) :=
    F.mapLinearMap K ∘ₗ Finsupp.linearCombination K fun x => U.ofField {c} x.1
  have hφ (u) : φ u = F.map (unitHom (U.fieldChains c u)) :=
    congrArg F.map (StatementNotions.ChainPairing.unitHom_sum u _).symm
  have h0 (u) : φ u = 0 ↔ U.fieldChains c u ∈ LinearMap.range ((U.blobComplex {c}).d 1 0).hom := by
    rw [← map_zero φ, hφ, hφ, map_zero, ← sub_zero (U.fieldChains c u),
      ← StatementNotions.ChainPairing.nonempty_homotopy_unitHom_iff, sub_zero]
    exact ⟨fun h => ⟨HomotopyCategory.homotopyOfEq _ _ h⟩, fun ⟨h⟩ =>
      HomotopyCategory.eq_of_homotopy _ _ h⟩
  have hle : U.relations c ≤ LinearMap.ker φ := fun u hu => (h0 u).2 (map_relations_le ⟨u, hu, rfl⟩)
  refine ⟨φ, fun f => ?_, fun x => congrArg F.map ((Finsupp.linearCombination_single K (1 : K)
    x).trans (one_smul K (U.ofField {c} x.1))), ?_, hle, fun hX => hle.antisymm' fun u hu => ?_⟩
  · obtain ⟨g, rfl⟩ := F.map_surjective f
    obtain ⟨z, rfl⟩ := StatementNotions.ChainPairing.unitHom_surjective g
    obtain ⟨u, rfl⟩ := (U.fieldChains_bijective c).2 z
    exact ⟨u, hφ u⟩
  · have hd (q : Blob X) : Minimal (· ∈ ({q} : Finset (Blob X))) q :=
      ⟨Finset.mem_singleton_self q, fun _ h _ => (Finset.mem_singleton.1 h).ge⟩
    refine Submodule.ext fun u => (h0 u).trans (Iff.trans ?_ (Iff.trans Submodule.mem_map
      (U.fieldChains_bijective c).1.mem_set_image))
    rw [LinearMap.range_eq_map, ← span_chain U {c} 1, Submodule.map_span, Submodule.map_span]
    refine iff_of_eq (congrArg (_ ∈ Submodule.span K ·) (Set.Subset.antisymm ?_ ?_))
    · rintro _ ⟨_, ⟨B, x, v, hx, rfl⟩, rfl⟩
      have hB : entries B = {B 0} := Finset.map_singleton B 0
      exact ⟨_, ⟨B 0, ⟨x, hx.1.2⟩, hB ▸ hx.1.1, v (B 0), hx.2 _ (hB ▸ hd (B 0)),
        (Finsupp.mapDomain_comp ..).symm⟩, (d_chain (x := ⟨x, hx.1.2⟩) hx).symm⟩
    · rintro _ ⟨u, ⟨q, x, hx, v, hv, hu⟩, rfl⟩
      let B : Fin 1 ↪ Blob X := ⟨fun _ => q, injective_of_subsingleton _⟩
      have hB : entries B = {q} := Finset.map_singleton B 0
      have hB' : U.IsDiagram {c} (entries B) x.1 (update 0 q v) := ⟨⟨hB ▸ hx, x.2⟩, fun t ht => by
        obtain rfl := Finset.mem_singleton.1 (hB ▸ ht.1)
        rwa [update_self]⟩
      refine ⟨_, ⟨B, x.1, _, hB', rfl⟩, (d_chain hB').trans (congrArg _ ?_)⟩
      refine Finsupp.mapDomain_injective Subtype.val_injective (Eq.trans ?_ hu.symm)
      rw [show B 0 = q from rfl, update_self, ← Finsupp.mapDomain_comp]
      rfl
  · obtain ⟨w, hw⟩ := (h0 u).1 hu
    exact (Submodule.Quotient.mk_eq_zero _).1 ((toSkeinModule_fieldChains u).symm.trans
      ((congrArg _ hw.symm).trans congr($(PLBlobComplexSanity.d_toSkeinModule_of_isBall U hX c) w)))

/-- **Maps to a space**: two maps from a ball with the same boundary value give homotopic chain maps
if and only if they are homotopic relative to the boundary. -/
theorem homotopic_iff [Nontrivial K] {T : Type} [TopologicalSpace T] {X : Manifold (n + 1)}
    (hX : X.IsBall) {x y : (maps (n + 1) T).Field X}
    (h : (maps (n + 1) T).bd x = (maps (n + 1) T).bd y) :
    let U := PLLocalRelationsSanity.homotopyRelations (n := n) K T
    Nonempty (Homotopy (U.ofField {(maps (n + 1) T).bd x} x) (U.ofField _ y)) ↔
      x.1.HomotopicRel y.1 (Set.range X.incl) :=
  StatementNotions.ChainPairing.nonempty_homotopy_unitHom_iff.trans
    (PLBlobComplexSanity.homologous_iff hX h)

/-- **Labelled points on a circle** give homotopic chain maps if and only if the products of their
labels agree: this is the Hochschild homology of degree zero of a commutative algebra. -/
theorem homotopic_circle_iff {A : Type} [CommRing A] [Algebra K A]
    {x y : (points 1 A).Field (cubeManifold 2).boundary} {c} :
    let U := PLLocalRelationsSanity.idealRelations K (n := 0) (⊥ : Ideal A)
    Nonempty (Homotopy (U.ofField {c} x) (U.ofField {c} y)) ↔ ∏ᶠ p, x.1 p = ∏ᶠ p, y.1 p :=
  (nonempty_homotopy_ofField_iff (fun _ _ _ => rfl) (isBall_cubeManifold 1)
    (.glue closeUp (.homeo (.refl _)))).trans sub_eq_zero

end PLBlob.PLBlobChainSanity

end
