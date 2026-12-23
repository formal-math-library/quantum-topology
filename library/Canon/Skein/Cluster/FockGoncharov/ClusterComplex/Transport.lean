import Canon.Skein.Cluster.FockGoncharov.ClusterComplex.Coordinates


noncomputable section

namespace ClusterEnsemble.Seed

open scoped Pointwise

variable {I : Type} [Fintype I] [DecidableEq I] (s : Seed I)


def wordStep (k : {k // k ∉ s.frozen}) : List {k // k ∉ s.frozen} → List {k // k ∉ s.frozen}
  | [] => [k]
  | l :: L => if l = k then L else k :: l :: L

theorem mem_wordStep {k m : {k // k ∉ s.frozen}} {L : List {k // k ∉ s.frozen}}
    (h : m ∈ s.wordStep k L) : m = k ∨ m ∈ L := by
  cases L with
  | nil => exact Or.inl (List.mem_singleton.1 h)
  | cons l L =>
    simp only [wordStep] at h
    split_ifs at h
    · exact Or.inr (List.mem_cons_of_mem _ h)
    · exact List.mem_cons.1 h

theorem wordStep_isChain (k : {k // k ∉ s.frozen}) {L : List {k // k ∉ s.frozen}}
    (hL : L.IsChain (· ≠ ·)) : (s.wordStep k L).IsChain (· ≠ ·) := by
  cases L with
  | nil => exact List.IsChain.singleton k
  | cons l L =>
    simp only [wordStep]
    split_ifs with h
    · exact hL.tail
    · exact List.isChain_cons_cons.2 ⟨fun e => h e.symm, hL⟩

theorem wordStep_wordStep (k : {k // k ∉ s.frozen}) {L : List {k // k ∉ s.frozen}}
    (hL : L.IsChain (· ≠ ·)) : s.wordStep k (s.wordStep k L) = L := by
  cases L with
  | nil => simp [wordStep]
  | cons l L =>
    by_cases h : l = k
    · subst h
      cases L with
      | nil => simp [wordStep]
      | cons m L =>
        have hm : l ≠ m := (List.isChain_cons_cons.1 hL).1
        simp [wordStep, Ne.symm hm]
    · simp [wordStep, h]

abbrev ReducedWord : Type := {L : List {k // k ∉ s.frozen} // L.IsChain (· ≠ ·)}

def wordPerm (k : {k // k ∉ s.frozen}) : Equiv.Perm s.ReducedWord :=
  Function.Involutive.toPerm (fun L => ⟨s.wordStep k L.1, s.wordStep_isChain k L.2⟩)
    fun L => Subtype.ext (s.wordStep_wordStep k L.2)

def wordAction : s.Simplex →* Equiv.Perm s.ReducedWord :=
  s.mutationCoxeterMatrix.toCoxeterSystem.lift ⟨fun k => s.wordPerm k, fun k l => by
    by_cases h : k = l
    · subst h
      refine Equiv.ext fun p => ?_
      simp only [mutationCoxeterMatrix, Matrix.of_apply, if_true, pow_one, Equiv.Perm.mul_apply,
        Equiv.Perm.one_apply]
      exact Function.Involutive.toPerm_involutive _ p
    · simp [mutationCoxeterMatrix, h]⟩

theorem wordAction_simple_eq (k : {k // k ∉ s.frozen}) :
    s.wordAction (s.mutationCoxeterMatrix.simple k) = s.wordPerm k :=
  s.mutationCoxeterMatrix.toCoxeterSystem.lift_apply_simple _ k

theorem wordAction_simple (k : {k // k ∉ s.frozen}) (L : s.ReducedWord) :
    (s.wordAction (s.mutationCoxeterMatrix.simple k) L).1 = s.wordStep k L.1 := by
  rw [wordAction_simple_eq]
  rfl

theorem wordProd_wordStep (k : {k // k ∉ s.frozen}) (L : List {k // k ∉ s.frozen}) :
    s.mutationCoxeterMatrix.toCoxeterSystem.wordProd (s.wordStep k L) =
      s.mutationCoxeterMatrix.simple k * s.mutationCoxeterMatrix.toCoxeterSystem.wordProd L := by
  cases L with
  | nil => simp [wordStep, CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_nil]
  | cons l L =>
    by_cases h : l = k
    · subst h
      rw [wordStep, if_pos rfl, CoxeterSystem.wordProd_cons, ← mul_assoc,
        ← CoxeterMatrix.toCoxeterSystem_simple, CoxeterSystem.simple_mul_simple_self, one_mul]
    · simp [wordStep, h, CoxeterSystem.wordProd_cons]

theorem wordProd_wordAction (u : s.Simplex) (L : s.ReducedWord) :
    s.mutationCoxeterMatrix.toCoxeterSystem.wordProd (s.wordAction u L).1 =
      u * s.mutationCoxeterMatrix.toCoxeterSystem.wordProd L.1 := by
  revert L
  refine s.mutationCoxeterMatrix.toCoxeterSystem.simple_induction_left
    (p := fun u => ∀ L : s.ReducedWord,
      s.mutationCoxeterMatrix.toCoxeterSystem.wordProd (s.wordAction u L).1 =
        u * s.mutationCoxeterMatrix.toCoxeterSystem.wordProd L.1) u
    (fun L => by simp) fun u k ih L => ?_
  rw [CoxeterMatrix.toCoxeterSystem_simple, map_mul, Equiv.Perm.mul_apply, wordAction_simple,
    wordProd_wordStep, ih, mul_assoc]

def normalForm (u : s.Simplex) : List {k // k ∉ s.frozen} :=
  (s.wordAction u ⟨[], List.IsChain.nil⟩).1

theorem normalForm_isChain (u : s.Simplex) : (s.normalForm u).IsChain (· ≠ ·) :=
  (s.wordAction u ⟨[], List.IsChain.nil⟩).2

theorem wordProd_normalForm (u : s.Simplex) :
    s.mutationCoxeterMatrix.toCoxeterSystem.wordProd (s.normalForm u) = u := by
  rw [normalForm, wordProd_wordAction]
  simp

theorem normalForm_simple (k : {k // k ∉ s.frozen}) :
    s.normalForm (s.mutationCoxeterMatrix.simple k) = [k] := by
  rw [normalForm, wordAction_simple]
  rfl

theorem simple_ne_one' (k : {k // k ∉ s.frozen}) : s.mutationCoxeterMatrix.simple k ≠ 1 := by
  intro h
  have e := s.normalForm_simple k
  rw [h, normalForm, map_one, Equiv.Perm.one_apply] at e
  exact List.cons_ne_nil _ _ e.symm

theorem wordAction_avoid {j : I} {u : s.Simplex} (hu : u ∈ s.vertexStabilizer j)
    (L : s.ReducedWord) (hL : ∀ m ∈ L.1, (m : I) ≠ j) :
    ∀ m ∈ (s.wordAction u L).1, (m : I) ≠ j := by
  have key : ∀ L : s.ReducedWord, (∀ m ∈ L.1, (m : I) ≠ j) →
      (∀ m ∈ (s.wordAction u L).1, (m : I) ≠ j) ∧
        ∀ m ∈ (s.wordAction u⁻¹ L).1, (m : I) ≠ j := by
    induction hu using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨k, hk, rfl⟩ := hx
      have hinv : (s.mutationCoxeterMatrix.simple k)⁻¹ = s.mutationCoxeterMatrix.simple k :=
        s.mutationCoxeterMatrix.toCoxeterSystem.inv_simple k
      intro L hL
      have h : ∀ m ∈ (s.wordAction (s.mutationCoxeterMatrix.simple k) L).1, (m : I) ≠ j := by
        intro m hm
        rw [wordAction_simple] at hm
        rcases s.mem_wordStep hm with rfl | hm
        · exact hk
        · exact hL m hm
      rw [hinv]
      exact ⟨h, h⟩
    | one =>
      intro L hL
      simp only [inv_one, map_one, Equiv.Perm.one_apply]
      exact ⟨hL, hL⟩
    | mul x y _ _ hx hy =>
      intro L hL
      refine ⟨?_, ?_⟩
      · rw [map_mul, Equiv.Perm.mul_apply]
        exact (hx _ (hy L hL).1).1
      · rw [mul_inv_rev, map_mul, Equiv.Perm.mul_apply]
        exact (hy _ (hx L hL).2).2
    | inv x _ hx =>
      intro L hL
      rw [inv_inv]
      exact (hx L hL).symm
  exact (key L hL).1

theorem eq_one_or_eq_simple_of_mem {k : I} {u : s.Simplex}
    (hu : ∀ j, j ≠ k → u ∈ s.vertexStabilizer j) :
    u = 1 ∨ ∃ k' : {k // k ∉ s.frozen}, (k' : I) = k ∧ u = s.mutationCoxeterMatrix.simple k' := by
  have hall : ∀ m ∈ s.normalForm u, (m : I) = k := fun m hm => by
    by_contra h
    exact s.wordAction_avoid (hu m h) ⟨[], List.IsChain.nil⟩ (by simp) m hm rfl
  have hu' := s.wordProd_normalForm u
  have hc := s.normalForm_isChain u
  generalize s.normalForm u = L at hall hu' hc
  match L, hall, hu', hc with
  | [], _, hu', _ =>
    left
    rw [← hu', CoxeterSystem.wordProd_nil]
  | [m], hall, hu', _ =>
    right
    refine ⟨m, hall m (List.mem_singleton_self m), ?_⟩
    rw [← hu', CoxeterSystem.wordProd_singleton, CoxeterMatrix.toCoxeterSystem_simple]
  | m :: m' :: L, hall, _, hc =>
    exfalso
    refine (List.isChain_cons_cons.1 hc).1 (Subtype.ext ?_)
    rw [hall m (List.mem_cons_self ..), hall m' (List.mem_cons_of_mem _ (List.mem_cons_self ..))]

theorem eq_one_of_forall_mem {u : s.Simplex} (hu : ∀ j, u ∈ s.vertexStabilizer j) : u = 1 := by
  have hnil : s.normalForm u = [] := List.eq_nil_iff_forall_not_mem.2 fun m hm =>
    s.wordAction_avoid (hu m) ⟨[], List.IsChain.nil⟩ (by simp) m hm rfl
  rw [← s.wordProd_normalForm u, hnil, CoxeterSystem.wordProd_nil]


theorem vertex_eq_vertex_iff {w w' : s.Simplex} {j : I} :
    s.vertex w j = s.vertex w' j ↔ w⁻¹ * w' ∈ s.vertexStabilizer j := by
  rw [vertex, vertex, Sigma.mk.inj_iff, heq_iff_eq, QuotientGroup.eq]
  exact and_iff_right rfl

theorem mem_facet_iff (w : s.Simplex) (v : s.Vertex) :
    v ∈ s.facet w ↔ ∃ j, s.vertex w j = v := by
  simp only [facet, Finset.mem_map, Finset.mem_univ, true_and]
  exact Iff.rfl

theorem eq_vertex_of_mem_facet {w : s.Simplex} {v : s.Vertex} (h : v ∈ s.facet w) :
    s.vertex w v.1 = v := by
  obtain ⟨j, rfl⟩ := (s.mem_facet_iff w v).1 h
  rfl

theorem card_facet (w : s.Simplex) : (s.facet w).card = Fintype.card I := by
  rw [facet, Finset.card_map, Finset.card_univ]

theorem facet_injective : Function.Injective s.facet := fun w w' h => by
  have hj : ∀ j, w⁻¹ * w' ∈ s.vertexStabilizer j := fun j => by
    have hm : s.vertex w j ∈ s.facet w' := h ▸ (s.mem_facet_iff w _).2 ⟨j, rfl⟩
    exact s.vertex_eq_vertex_iff.1 (s.eq_vertex_of_mem_facet hm).symm
  exact inv_mul_eq_one.1 (s.eq_one_of_forall_mem hj)

omit [Fintype I] [DecidableEq I] in
theorem perm_smul_finset_erase {α : Type*} [DecidableEq α] (τ : Equiv.Perm α) (F : Finset α)
    (x : α) : τ • F.erase x = (τ • F).erase (τ • x) := by
  ext y
  simp only [Finset.mem_erase, ← Finset.inv_smul_mem_iff, ne_eq, inv_smul_eq_iff]

open scoped Classical in
theorem erase_facet_injective (w : s.Simplex) {a b : I}
    (h : (s.facet w).erase (s.vertex w a) = (s.facet w).erase (s.vertex w b)) : a = b := by
  by_contra hab
  have hm : s.vertex w a ∈ (s.facet w).erase (s.vertex w b) :=
    Finset.mem_erase.2 ⟨fun h' => hab (congrArg Sigma.fst h'), (s.mem_facet_iff w _).2 ⟨a, rfl⟩⟩
  rw [← h] at hm
  exact (Finset.mem_erase.1 hm).1 rfl


section Transport

open scoped Classical

variable {s}

theorem smul_faces_of_mem {d : Equiv.Perm s.Vertex} (hd : d ∈ s.exchangeStabilizer) :
    d • s.simplicialComplex.faces = s.simplicialComplex.faces :=
  MulAction.mem_stabilizer_iff.1 (Subgroup.mem_inf.1 hd).1

theorem smul_levelSet_of_mem {d : Equiv.Perm s.Vertex} (hd : d ∈ s.exchangeStabilizer) (q : ℚ) :
    d • {t | s.clusterFunction t q} = {t | s.clusterFunction t q} :=
  MulAction.mem_stabilizer_iff.1 (Subgroup.mem_iInf.1 (Subgroup.mem_inf.1 hd).2 q)

theorem exists_smul_facet {d : Equiv.Perm s.Vertex} (hd : d ∈ s.exchangeStabilizer)
    (w : s.Simplex) : ∃ w', d • s.facet w = s.facet w' := by
  by_cases hne : (s.facet w).Nonempty
  · have hf : d • s.facet w ∈ s.simplicialComplex.faces := by
      rw [← smul_faces_of_mem hd]
      exact Set.smul_mem_smul_set ⟨hne, w, subset_rfl⟩
    obtain ⟨-, w', hsub⟩ := hf
    refine ⟨w', Finset.eq_of_subset_of_card_le hsub ?_⟩
    rw [Finset.card_smul_finset, card_facet, card_facet]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    exact ⟨w, by rw [hne, Finset.smul_finset_empty]⟩

def transportSimplex (d : s.exchangeStabilizer) (w : s.Simplex) : s.Simplex :=
  (exists_smul_facet d.2 w).choose

theorem smul_facet_transport (d : s.exchangeStabilizer) (w : s.Simplex) :
    (d : Equiv.Perm s.Vertex) • s.facet w = s.facet (transportSimplex d w) :=
  (exists_smul_facet d.2 w).choose_spec

theorem transportSimplex_eq_iff (d : s.exchangeStabilizer) (w w' : s.Simplex) :
    transportSimplex d w = w' ↔ (d : Equiv.Perm s.Vertex) • s.facet w = s.facet w' := by
  rw [smul_facet_transport]
  exact ⟨fun h => h ▸ rfl, fun h => s.facet_injective h⟩

theorem transportSimplex_eq_of_apply (d : s.exchangeStabilizer) {w w' : s.Simplex}
    (h : ∀ j, ∃ i, (d : Equiv.Perm s.Vertex) (s.vertex w j) = s.vertex w' i) :
    transportSimplex d w = w' := by
  rw [transportSimplex_eq_iff]
  refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_smul_finset.1 hx
    obtain ⟨j, rfl⟩ := (s.mem_facet_iff w y).1 hy
    obtain ⟨i, hi⟩ := h j
    rw [Equiv.Perm.smul_def, hi]
    exact (s.mem_facet_iff w' _).2 ⟨i, rfl⟩
  · rw [Finset.card_smul_finset, card_facet, card_facet]

theorem apply_vertex_eq (d : s.exchangeStabilizer) (w : s.Simplex) (j : I) :
    (d : Equiv.Perm s.Vertex) (s.vertex w j) =
      s.vertex (transportSimplex d w) ((d : Equiv.Perm s.Vertex) (s.vertex w j)).1 := by
  have hm : (d : Equiv.Perm s.Vertex) (s.vertex w j) ∈ s.facet (transportSimplex d w) := by
    rw [← smul_facet_transport]
    exact Finset.smul_mem_smul_finset ((s.mem_facet_iff w _).2 ⟨j, rfl⟩)
  exact (s.eq_vertex_of_mem_facet hm).symm

theorem decoration_injective (d : s.exchangeStabilizer) (w : s.Simplex) :
    Function.Injective fun j => ((d : Equiv.Perm s.Vertex) (s.vertex w j)).1 := by
  intro a b h
  have e : (d : Equiv.Perm s.Vertex) (s.vertex w a) = (d : Equiv.Perm s.Vertex) (s.vertex w b) := by
    rw [apply_vertex_eq d w a, apply_vertex_eq d w b]
    exact congrArg _ h
  exact congrArg Sigma.fst ((d : Equiv.Perm s.Vertex).injective e)

theorem decoration_eq (d : s.exchangeStabilizer) (w : s.Simplex) (j : I) :
    ((d : Equiv.Perm s.Vertex) (s.vertex w j)).1 =
      ((d : Equiv.Perm s.Vertex) (s.vertex 1 j)).1 := by
  revert j
  refine s.mutationCoxeterMatrix.toCoxeterSystem.simple_induction_right
    (p := fun w => ∀ j, ((d : Equiv.Perm s.Vertex) (s.vertex w j)).1 =
      ((d : Equiv.Perm s.Vertex) (s.vertex 1 j)).1) w (fun _ => rfl) fun w k ih j => ?_
  rw [CoxeterMatrix.toCoxeterSystem_simple]
  have hne : ∀ i, i ≠ (k : I) → ((d : Equiv.Perm s.Vertex)
      (s.vertex (w * s.mutationCoxeterMatrix.simple k) i)).1 =
        ((d : Equiv.Perm s.Vertex) (s.vertex w i)).1 := fun i hi => by
    rw [vertex_mul_simple_of_ne s w k hi]
  by_cases hj : j = k
  · subst hj
    obtain ⟨m, hm⟩ := (Finite.injective_iff_surjective.1 (decoration_injective d w))
      ((d : Equiv.Perm s.Vertex) (s.vertex (w * s.mutationCoxeterMatrix.simple k) k)).1
    simp only at hm
    by_cases hmk : m = k
    · rw [← hm, hmk, ih]
    · exfalso
      refine hmk (decoration_injective d (w * s.mutationCoxeterMatrix.simple k) ?_)
      simp only
      rw [hne m hmk, hm]
  · rw [hne j hj, ih]

def decorationPerm (d : s.exchangeStabilizer) : Equiv.Perm I :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (decoration_injective d 1))

theorem apply_fst (d : s.exchangeStabilizer) (v : s.Vertex) :
    ((d : Equiv.Perm s.Vertex) v).1 = decorationPerm d v.1 := by
  obtain ⟨w, hw⟩ := s.exists_vertex_eq v
  have e := decoration_eq d w v.1
  rw [hw] at e
  exact e

theorem apply_vertex (d : s.exchangeStabilizer) (w : s.Simplex) (j : I) :
    (d : Equiv.Perm s.Vertex) (s.vertex w j) =
      s.vertex (transportSimplex d w) (decorationPerm d j) := by
  rw [apply_vertex_eq d w j, apply_fst]
  rfl

theorem decorationPerm_eq_of_apply (d : s.exchangeStabilizer) {w w' : s.Simplex}
    {σ' : Equiv.Perm I}
    (h : ∀ j, (d : Equiv.Perm s.Vertex) (s.vertex w j) = s.vertex w' (σ' j)) :
    decorationPerm d = σ' := by
  ext j
  have e := apply_fst d (s.vertex w j)
  rw [h j] at e
  exact e.symm

theorem exchangeMatrixAt_transport (d : s.exchangeStabilizer) (w : s.Simplex) (a b : I) :
    s.exchangeMatrixAt (transportSimplex d w) (decorationPerm d a) (decorationPerm d b) =
      s.exchangeMatrixAt w a b := by
  have ht : s.clusterFunction (s.facet w, (s.facet w).erase (s.vertex w a),
      (s.facet w).erase (s.vertex w b)) (s.exchangeMatrixAt w a b) := ⟨w, a, b, rfl, rfl⟩
  have hmem : (d : Equiv.Perm s.Vertex) • (s.facet w, (s.facet w).erase (s.vertex w a),
      (s.facet w).erase (s.vertex w b)) ∈ {t | s.clusterFunction t (s.exchangeMatrixAt w a b)} := by
    rw [← smul_levelSet_of_mem d.2]
    exact Set.smul_mem_smul_set ht
  obtain ⟨w₂, a₂, b₂, he, hq⟩ := hmem
  rw [Prod.smul_mk, Prod.smul_mk, perm_smul_finset_erase, perm_smul_finset_erase,
    smul_facet_transport, Equiv.Perm.smul_def, Equiv.Perm.smul_def, apply_vertex,
    apply_vertex] at he
  simp only [Prod.mk.injEq] at he
  obtain ⟨h1, h2, h3⟩ := he
  obtain rfl := s.facet_injective h1
  rw [s.erase_facet_injective _ h2, s.erase_facet_injective _ h3, hq]

theorem transportSimplex_mul_simple (d : s.exchangeStabilizer) (w : s.Simplex)
    (k : {k // k ∉ s.frozen}) : ∃ k' : {k // k ∉ s.frozen}, (k' : I) = decorationPerm d k ∧
      transportSimplex d (w * s.mutationCoxeterMatrix.simple k) =
        transportSimplex d w * s.mutationCoxeterMatrix.simple k' := by
  set w' := transportSimplex d w
  set w'' := transportSimplex d (w * s.mutationCoxeterMatrix.simple k)
  have hj : ∀ j, j ≠ decorationPerm d k → w'⁻¹ * w'' ∈ s.vertexStabilizer j := fun j hj => by
    obtain ⟨i, rfl⟩ := (decorationPerm d).surjective j
    have hi : i ≠ (k : I) := fun h => hj (h ▸ rfl)
    have e := congrArg (d : Equiv.Perm s.Vertex) (vertex_mul_simple_of_ne s w k hi)
    rw [apply_vertex, apply_vertex] at e
    exact s.vertex_eq_vertex_iff.1 e.symm
  rcases s.eq_one_or_eq_simple_of_mem hj with h | ⟨k', hk', h⟩
  · exfalso
    have e : w'' = w' := (inv_mul_eq_one.1 h).symm
    have hf : (d : Equiv.Perm s.Vertex) • s.facet (w * s.mutationCoxeterMatrix.simple k) =
        (d : Equiv.Perm s.Vertex) • s.facet w := by
      rw [smul_facet_transport, smul_facet_transport]
      exact congrArg s.facet e
    have hw := s.facet_injective (MulAction.injective (d : Equiv.Perm s.Vertex) hf)
    exact s.simple_ne_one' k (mul_eq_left.1 hw)
  · exact ⟨k', hk', (inv_mul_eq_iff_eq_mul.1 h)⟩

theorem decorationPerm_mem_per (d : s.exchangeStabilizer) : decorationPerm d ∈ s.per := by
  have hmut : ∀ k, k ∉ s.frozen → decorationPerm d k ∉ s.frozen := fun k hk => by
    obtain ⟨k', hk', -⟩ := transportSimplex_mul_simple d 1 ⟨k, hk⟩
    exact hk' ▸ k'.2
  let f : {k // k ∉ s.frozen} → {k // k ∉ s.frozen} := fun k => ⟨decorationPerm d k, hmut k k.2⟩
  have hf : Function.Surjective f := Finite.injective_iff_surjective.1 fun a b h =>
    Subtype.ext ((decorationPerm d).injective (congrArg Subtype.val h))
  refine MulAction.mem_stabilizer_iff.2 (Set.ext fun x => ?_)
  rw [Set.mem_smul_set_iff_inv_smul_mem, Equiv.Perm.smul_def]
  constructor
  · intro hx
    by_contra hx'
    obtain ⟨k, hk⟩ := hf ⟨x, hx'⟩
    have e : (decorationPerm d)⁻¹ x = k := by
      rw [Equiv.Perm.inv_eq_iff_eq]
      exact (congrArg Subtype.val hk).symm
    exact k.2 (e ▸ hx)
  · intro hx
    by_contra hx'
    have h := hmut _ hx'
    rw [show decorationPerm d ((decorationPerm d)⁻¹ x) = x from
      (decorationPerm d).apply_symm_apply x] at h
    exact h hx

theorem IsAAssignment.comp_transport {K : Type*} [Field K] {A : s.Vertex → K}
    (hA : s.IsAAssignment A) (d : s.exchangeStabilizer) :
    s.IsAAssignment (A ∘ (d : Equiv.Perm s.Vertex)) := by
  refine ⟨fun v => hA.1 _, fun w k => ?_⟩
  obtain ⟨k', hk', hT⟩ := transportSimplex_mul_simple d w k
  have he : ∀ b, s.exchangeMatrixAt w k b =
      s.exchangeMatrixAt (transportSimplex d w) k' (decorationPerm d b) := fun b => by
    rw [hk', exchangeMatrixAt_transport]
  simp only [Function.comp_apply, apply_vertex, hT, he]
  rw [← hk', hA.2 (transportSimplex d w) k',
    Equiv.prod_comp (decorationPerm d) (fun c => A (s.vertex (transportSimplex d w) c) ^
      ⌊s.exchangeMatrixAt (transportSimplex d w) k' c⌋.toNat),
    Equiv.prod_comp (decorationPerm d) (fun c => A (s.vertex (transportSimplex d w) c) ^
      (-⌊s.exchangeMatrixAt (transportSimplex d w) k' c⌋).toNat)]

def transportX {K : Type*} (d : s.exchangeStabilizer) (X : s.Simplex → I → K) :
    s.Simplex → I → K :=
  fun w a => X (transportSimplex d w) (decorationPerm d a)

theorem IsXAssignment.transport {K : Type*} [Field K] {X : s.Simplex → I → K}
    (hX : s.IsXAssignment X) (d : s.exchangeStabilizer) : s.IsXAssignment (transportX d X) := by
  refine ⟨fun w a => hX.1 _ _, fun w k a => ?_⟩
  obtain ⟨k', hk', hT⟩ := transportSimplex_mul_simple d w k
  simp only [transportX, hT]
  rw [hX.2 (transportSimplex d w) k' (decorationPerm d a), hk', exchangeMatrixAt_transport]
  simp only [Equiv.apply_eq_iff_eq]

theorem genericAAssignment_comp_transport (d : s.exchangeStabilizer) :
    s.genericAAssignment ∘ (d : Equiv.Perm s.Vertex) = s.aAssignmentOf _
      (fun j => s.genericAAssignment (s.vertex (transportSimplex d 1) (decorationPerm d j))) := by
  obtain ⟨h0, h1, hmul, hinv, -, -⟩ := positiveCone_props I
  obtain ⟨hA', hinit, -⟩ := s.isAAssignment_aAssignmentOf _ (positiveCone I) h0 h1 hmul hinv
    (positiveCone_add I) (fun j => s.genericAAssignment_spec.2 _)
  refine IsAAssignment.eq_of_initial s (s.genericAAssignment_spec.1.1.comp_transport d) hA'
    fun j => ?_
  rw [hinit, Function.comp_apply, apply_vertex]

theorem transportX_genericXAssignment (d : s.exchangeStabilizer) :
    transportX d s.genericXAssignment =
      s.xAssignmentOf _ (transportX d s.genericXAssignment 1) := by
  obtain ⟨h0, h1, hmul, hinv, hadd, -⟩ := positiveCone_props I
  obtain ⟨hX', -⟩ := s.isXAssignment_xAssignmentOf _ (positiveCone I) h0 h1 hmul hinv hadd
    (x₀ := transportX d s.genericXAssignment 1) fun j => s.genericXAssignment_spec.2 _ _
  exact IsXAssignment.eq_of_initial s (s.genericXAssignment_spec.1.1.transport d) hX'
    (s.xAssignmentOf_one _ _).symm

theorem transportSimplex_mul (d₁ d₂ : s.exchangeStabilizer) (w : s.Simplex) :
    transportSimplex (d₁ * d₂) w = transportSimplex d₁ (transportSimplex d₂ w) := by
  rw [transportSimplex_eq_iff, Subgroup.coe_mul, mul_smul, smul_facet_transport,
    smul_facet_transport]

theorem decorationPerm_mul (d₁ d₂ : s.exchangeStabilizer) :
    decorationPerm (d₁ * d₂) = decorationPerm d₁ * decorationPerm d₂ := by
  ext j
  have e := apply_fst (d₁ * d₂) (s.vertex 1 j)
  rw [Subgroup.coe_mul, Equiv.Perm.mul_apply, apply_fst, apply_fst] at e
  exact e.symm

theorem mem_exchangeStabilizer_of (γ : Equiv.Perm s.Vertex) (τ : s.Simplex → s.Simplex)
    (σ : Equiv.Perm I) (hτ : Function.Surjective τ)
    (hv : ∀ w j, γ (s.vertex w j) = s.vertex (τ w) (σ j))
    (hε : ∀ w a b, s.exchangeMatrixAt (τ w) (σ a) (σ b) = s.exchangeMatrixAt w a b) :
    γ ∈ s.exchangeStabilizer := by
  have hσ : ∀ i, σ (σ⁻¹ i) = i := fun i => σ.apply_symm_apply i
  have hvinv : ∀ w i, γ⁻¹ (s.vertex (τ w) i) = s.vertex w (σ⁻¹ i) := fun w i => by
    rw [Equiv.Perm.inv_eq_iff_eq, hv, hσ]
  have hfacet : ∀ w, γ • s.facet w = s.facet (τ w) := fun w => by
    ext x
    rw [Finset.mem_smul_finset, s.mem_facet_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨j, rfl⟩ := (s.mem_facet_iff w y).1 hy
      exact ⟨σ j, (hv w j).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨s.vertex w (σ⁻¹ i), (s.mem_facet_iff w _).2 ⟨_, rfl⟩, by
        rw [Equiv.Perm.smul_def, hv, hσ]⟩
  have hfacet' : ∀ w, γ⁻¹ • s.facet (τ w) = s.facet w := fun w => by
    rw [inv_smul_eq_iff, hfacet]
  refine Subgroup.mem_inf.2 ⟨MulAction.mem_stabilizer_iff.2 (Set.ext fun t => ?_),
    Subgroup.mem_iInf.2 fun q => MulAction.mem_stabilizer_iff.2 (Set.ext fun t => ?_)⟩
  · rw [Set.mem_smul_set_iff_inv_smul_mem]
    constructor
    · rintro ⟨hn, w, hw⟩
      refine ⟨?_, τ w, ?_⟩
      · rw [← smul_inv_smul γ t]
        exact hn.smul_finset
      · rw [← smul_inv_smul γ t, ← hfacet]
        exact Finset.smul_finset_subset_smul_finset hw
    · rintro ⟨hn, w, hw⟩
      obtain ⟨w₀, rfl⟩ := hτ w
      exact ⟨hn.smul_finset, w₀, hfacet' w₀ ▸ Finset.smul_finset_subset_smul_finset hw⟩
  · rw [Set.mem_smul_set_iff_inv_smul_mem]
    constructor
    · rintro ⟨w, a, b, he, hq⟩
      refine ⟨τ w, σ a, σ b, ?_, by rw [hq, hε]⟩
      rw [← smul_inv_smul γ t, he, Prod.smul_mk, Prod.smul_mk, perm_smul_finset_erase,
        perm_smul_finset_erase, hfacet, Equiv.Perm.smul_def, Equiv.Perm.smul_def, hv, hv]
    · rintro ⟨w, a, b, rfl, hq⟩
      obtain ⟨w₀, rfl⟩ := hτ w
      refine ⟨w₀, σ⁻¹ a, σ⁻¹ b, ?_, ?_⟩
      · rw [Prod.smul_mk, Prod.smul_mk, perm_smul_finset_erase, perm_smul_finset_erase,
          hfacet', Equiv.Perm.smul_def, Equiv.Perm.smul_def, hvinv, hvinv]
      · rw [hq, ← hε w₀ (σ⁻¹ a) (σ⁻¹ b), hσ, hσ]

theorem transportX_mul {K : Type*} (d₁ d₂ : s.exchangeStabilizer) (X : s.Simplex → I → K) :
    transportX (d₁ * d₂) X = transportX d₂ (transportX d₁ X) := by
  funext w a
  simp only [transportX, transportSimplex_mul, decorationPerm_mul, Equiv.Perm.mul_apply]

theorem transportX_one {K : Type*} (X : s.Simplex → I → K) : transportX 1 X = X := by
  have hv : ∀ w j, ((1 : s.exchangeStabilizer) : Equiv.Perm s.Vertex) (s.vertex w j) =
      s.vertex w ((1 : Equiv.Perm I) j) := fun _ _ => rfl
  funext w a
  rw [transportX, transportSimplex_eq_of_apply 1 fun j => ⟨_, hv w j⟩,
    decorationPerm_eq_of_apply 1 (hv w), Equiv.Perm.one_apply]

theorem mem_coordinateStabilizerX_iff (γ : Equiv.Perm s.Vertex) :
    γ ∈ s.coordinateStabilizerX ↔ ∃ h : γ ∈ s.exchangeStabilizer,
      transportX ⟨γ, h⟩ s.genericXAssignment = s.genericXAssignment := by
  rw [coordinateStabilizerX_eq_genericX, Subgroup.mem_inf, Subgroup.mem_iInf]
  set X := s.genericXAssignment
  have hsm : ∀ (d : s.exchangeStabilizer) w j, (d : Equiv.Perm s.Vertex) •
      (s.facet w, (s.facet w).erase (s.vertex w j)) = (s.facet (transportSimplex d w),
        (s.facet (transportSimplex d w)).erase
          (s.vertex (transportSimplex d w) (decorationPerm d j))) := fun d w j => by
    rw [Prod.smul_mk, perm_smul_finset_erase, smul_facet_transport, Equiv.Perm.smul_def,
      apply_vertex]
  have hsub : ∀ d : s.exchangeStabilizer, transportX d X = X → ∀ q,
      (d : Equiv.Perm s.Vertex) • {p | ∃ w j, p = (s.facet w, (s.facet w).erase (s.vertex w j)) ∧
        X w j = q} ⊆ {p | ∃ w j, p = (s.facet w, (s.facet w).erase (s.vertex w j)) ∧
          X w j = q} := by
    rintro d hd q _ ⟨_, ⟨w, j, rfl, hq⟩, rfl⟩
    refine ⟨transportSimplex d w, decorationPerm d j, hsm d w j, ?_⟩
    rw [← hq, ← congrFun (congrFun hd w) j]
    rfl
  constructor
  · rintro ⟨h, hq⟩
    refine ⟨h, funext fun w => funext fun j => ?_⟩
    obtain ⟨w₂, j₂, he, hX⟩ := (Set.ext_iff.1 (MulAction.mem_stabilizer_iff.1 (hq (X w j)))
      ((γ : Equiv.Perm s.Vertex) • (s.facet w, (s.facet w).erase (s.vertex w j)))).1
      (Set.smul_mem_smul_set ⟨w, j, rfl, rfl⟩)
    rw [hsm ⟨γ, h⟩ w j] at he
    simp only [Prod.mk.injEq] at he
    obtain rfl := s.facet_injective he.1
    have hj := s.erase_facet_injective _ he.2
    rw [← hj] at hX
    exact hX
  · rintro ⟨h, hX⟩
    refine ⟨h, fun q => MulAction.mem_stabilizer_iff.2 (Set.Subset.antisymm
      (hsub ⟨γ, h⟩ hX q) ?_)⟩
    have hinv : transportX (⟨γ, h⟩⁻¹ : s.exchangeStabilizer) X = X := by
      conv_lhs => rw [← hX]
      rw [← transportX_mul, mul_inv_cancel, transportX_one]
    have h2 := Set.smul_set_mono (a := γ) (hsub _ hinv q)
    rwa [Subgroup.coe_inv, smul_inv_smul] at h2

end Transport


section Specialisation

open scoped Classical

variable {s}

theorem IsAAssignment.map {K L : Type*} [Field K] [Field L] {A : s.Vertex → K}
    (hA : s.IsAAssignment A) (ψ : K →+* L) : s.IsAAssignment (ψ ∘ A) := by
  refine ⟨fun v => (map_ne_zero ψ).2 (hA.1 v), fun w k => ?_⟩
  simp only [Function.comp_apply]
  rw [← map_mul, hA.2 w k, map_add, map_prod, map_prod]
  simp only [map_pow]

theorem IsXAssignment.map {K L : Type*} [Field K] [Field L] {X : s.Simplex → I → K}
    (hX : s.IsXAssignment X) (ψ : K →+* L) : s.IsXAssignment fun w a => ψ (X w a) := by
  refine ⟨fun w a => (map_ne_zero ψ).2 (hX.1 w a), fun w k a => ?_⟩
  beta_reduce
  rw [hX.2 w k a]
  split_ifs
  · exact map_inv₀ ψ _
  · rw [map_mul, map_zpow₀, map_add, map_one, map_zpow₀]

theorem genericAAssignment_comp_transport_eq_map (d : s.exchangeStabilizer)
    (ψ : FractionRing (MvPolynomial I ℤ) →+* FractionRing (MvPolynomial I ℤ))
    (hψ : ∀ j, ψ (algebraMap _ _ (MvPolynomial.X (R := ℤ) j)) =
      s.genericAAssignment (s.vertex (transportSimplex d 1) (decorationPerm d j))) :
    s.genericAAssignment ∘ (d : Equiv.Perm s.Vertex) = ψ ∘ s.genericAAssignment :=
  IsAAssignment.eq_of_initial s (s.genericAAssignment_spec.1.1.comp_transport d)
    (s.genericAAssignment_spec.1.1.map ψ) fun j => by
      rw [Function.comp_apply, apply_vertex, Function.comp_apply,
        s.genericAAssignment_spec.1.2 j, hψ]

theorem transportX_genericXAssignment_eq_map (d : s.exchangeStabilizer)
    (ψ : FractionRing (MvPolynomial I ℤ) →+* FractionRing (MvPolynomial I ℤ))
    (hψ : ∀ j, ψ (algebraMap _ _ (MvPolynomial.X (R := ℤ) j)) =
      s.genericXAssignment (transportSimplex d 1) (decorationPerm d j)) :
    transportX d s.genericXAssignment = fun w a => ψ (s.genericXAssignment w a) :=
  IsXAssignment.eq_of_initial s (s.genericXAssignment_spec.1.1.transport d)
    (s.genericXAssignment_spec.1.1.map ψ) (funext fun j => by
      rw [transportX, s.genericXAssignment_spec.1.2 j, hψ])

theorem normal_coordinateStabilizerA_of
    (h : ∀ d : s.exchangeStabilizer, ∃ φ : FractionRing (MvPolynomial I ℤ) →
      FractionRing (MvPolynomial I ℤ),
        s.genericAAssignment ∘ (d : Equiv.Perm s.Vertex) = φ ∘ s.genericAAssignment) :
    (s.coordinateStabilizerA.subgroupOf s.exchangeStabilizer).Normal where
  conj_mem δ hδ d := by
    rw [Subgroup.mem_subgroupOf, mem_coordinateStabilizerA_iff] at hδ ⊢
    refine ⟨(d * δ * d⁻¹).2, fun v => ?_⟩
    obtain ⟨φ, hφ⟩ := h d
    have key : ∀ u, s.genericAAssignment ((d : Equiv.Perm s.Vertex) ((δ : Equiv.Perm s.Vertex) u))
        = s.genericAAssignment ((d : Equiv.Perm s.Vertex) u) := fun u => by
      have e1 := congrFun hφ ((δ : Equiv.Perm s.Vertex) u)
      have e2 := congrFun hφ u
      simp only [Function.comp_apply] at e1 e2
      rw [e1, e2, hδ.2 u]
    have hd : (d : Equiv.Perm s.Vertex) ((d : Equiv.Perm s.Vertex)⁻¹ v) = v :=
      Equiv.apply_symm_apply _ v
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.mul_apply]
    rw [key, hd]

theorem normal_coordinateStabilizerX_of
    (h : ∀ d : s.exchangeStabilizer, ∃ φ : FractionRing (MvPolynomial I ℤ) →
      FractionRing (MvPolynomial I ℤ),
        transportX d s.genericXAssignment = fun w a => φ (s.genericXAssignment w a)) :
    (s.coordinateStabilizerX.subgroupOf s.exchangeStabilizer).Normal where
  conj_mem δ hδ d := by
    rw [Subgroup.mem_subgroupOf, mem_coordinateStabilizerX_iff] at hδ ⊢
    obtain ⟨hδD, hδX⟩ := hδ
    refine ⟨(d * δ * d⁻¹).2, ?_⟩
    obtain ⟨φ, hφ⟩ := h d
    have hδ' : transportX δ s.genericXAssignment = s.genericXAssignment := hδX
    change transportX (d * δ * d⁻¹) s.genericXAssignment = s.genericXAssignment
    have hcomm : transportX δ (fun w a => φ (s.genericXAssignment w a)) =
        fun w a => φ (transportX δ s.genericXAssignment w a) := rfl
    rw [transportX_mul, transportX_mul, hφ, hcomm, hδ', ← hφ, ← transportX_mul, mul_inv_cancel,
      transportX_one]

theorem normal_coordinateStabilizer_of
    (hA : ∀ d : s.exchangeStabilizer, ∃ φ : FractionRing (MvPolynomial I ℤ) →
      FractionRing (MvPolynomial I ℤ),
        s.genericAAssignment ∘ (d : Equiv.Perm s.Vertex) = φ ∘ s.genericAAssignment)
    (hX : ∀ d : s.exchangeStabilizer, ∃ φ : FractionRing (MvPolynomial I ℤ) →
      FractionRing (MvPolynomial I ℤ),
        transportX d s.genericXAssignment = fun w a => φ (s.genericXAssignment w a)) :
    (s.coordinateStabilizer.subgroupOf s.exchangeStabilizer).Normal := by
  have hNA := normal_coordinateStabilizerA_of hA
  have hNX := normal_coordinateStabilizerX_of hX
  refine ⟨fun δ hδ d => ?_⟩
  rw [Subgroup.mem_subgroupOf, coordinateStabilizer, Subgroup.mem_inf] at hδ ⊢
  exact ⟨Subgroup.mem_subgroupOf.1 (hNA.conj_mem δ (Subgroup.mem_subgroupOf.2 hδ.1) d),
    Subgroup.mem_subgroupOf.1 (hNX.conj_mem δ (Subgroup.mem_subgroupOf.2 hδ.2) d)⟩

end Specialisation


def relabelField (J : Type) (σ : Equiv.Perm J) :
    FractionRing (MvPolynomial J ℤ) ≃+* FractionRing (MvPolynomial J ℤ) :=
  IsFractionRing.ringEquivOfRingEquiv (MvPolynomial.renameEquiv ℤ σ).toRingEquiv

theorem relabelField_X (J : Type) (σ : Equiv.Perm J) (j : J) :
    relabelField J σ (algebraMap _ _ (MvPolynomial.X (R := ℤ) j)) =
      algebraMap _ _ (MvPolynomial.X (R := ℤ) (σ j)) := by
  rw [relabelField, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  simp


section Independence

open MvPolynomial

omit [Fintype I] in
theorem injective_aeval_update_div {k : I} {N : MvPolynomial I ℤ} (hN : N ≠ 0)
    (hNk : ∃ N' : MvPolynomial {j // j ≠ k} ℤ, rename Subtype.val N' = N) :
    Function.Injective (aeval (R := ℤ) (Function.update
      (fun j => algebraMap (MvPolynomial I ℤ) (FractionRing (MvPolynomial I ℤ)) (X j)) k
      (algebraMap (MvPolynomial I ℤ) (FractionRing (MvPolynomial I ℤ)) N /
        algebraMap (MvPolynomial I ℤ) (FractionRing (MvPolynomial I ℤ)) (X k)))) := by
  classical
  have hx : (X k * N : MvPolynomial I ℤ) ≠ 0 := mul_ne_zero (X_ne_zero k) hN
  have hRL : Function.Injective (algebraMap (MvPolynomial I ℤ)
      (Localization.Away (X k * N : MvPolynomial I ℤ))) :=
    IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hx)
  have hxu : IsUnit (algebraMap (MvPolynomial I ℤ)
      (Localization.Away (X k * N : MvPolynomial I ℤ)) (X k) *
      algebraMap (MvPolynomial I ℤ) (Localization.Away (X k * N : MvPolynomial I ℤ)) N) := by
    rw [← map_mul]
    exact IsLocalization.Away.algebraMap_isUnit _
  have hXu := isUnit_of_mul_isUnit_left hxu
  have hNu := isUnit_of_mul_isUnit_right hxu
  set t : Localization.Away (X k * N : MvPolynomial I ℤ) :=
    algebraMap (MvPolynomial I ℤ) _ N * ↑(hXu.unit⁻¹) with htdef
  have ht : IsUnit t := hNu.mul (Units.isUnit _)
  have htX : t * algebraMap (MvPolynomial I ℤ) _ (X k) =
      algebraMap (MvPolynomial I ℤ) _ N := by
    rw [htdef, mul_assoc, IsUnit.val_inv_mul, mul_one]
  have hid : ∀ p : MvPolynomial I ℤ, aeval (fun j => algebraMap (MvPolynomial I ℤ)
      (Localization.Away (X k * N : MvPolynomial I ℤ)) (X j)) p =
        algebraMap (MvPolynomial I ℤ) _ p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [aeval_C, IsScalarTower.algebraMap_apply ℤ (MvPolynomial I ℤ) _ a]
      rfl
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | mul_X p i hp => rw [map_mul, map_mul, hp, aeval_X]
  let e0 : MvPolynomial I ℤ →+* Localization.Away (X k * N : MvPolynomial I ℤ) :=
    (aeval (Function.update (fun j => algebraMap (MvPolynomial I ℤ) _ (X j)) k t)).toRingHom
  have e0X : ∀ j, j ≠ k → e0 (X j) = algebraMap (MvPolynomial I ℤ) _ (X j) := fun j hj => by
    change aeval _ (X j) = _
    rw [aeval_X, Function.update_of_ne hj]
  have e0Xk : e0 (X k) = t := by
    change aeval _ (X k) = _
    rw [aeval_X, Function.update_self]
  have e0N : e0 N = algebraMap (MvPolynomial I ℤ) _ N := by
    obtain ⟨N', hN'⟩ := hNk
    change aeval _ N = _
    have h1 : ∀ g : I → Localization.Away (X k * N : MvPolynomial I ℤ),
        aeval g N = aeval (g ∘ Subtype.val) N' := fun g => by
      rw [← aeval_rename]
      exact congrArg (aeval g) hN'.symm
    rw [h1, ← hid N, h1]
    congr 2
    funext j
    exact Function.update_of_ne j.2 _ _
  have hunit : IsUnit (e0 (X k * N)) := by
    rw [map_mul, e0Xk, e0N]
    exact ht.mul hNu
  let E : Localization.Away (X k * N : MvPolynomial I ℤ) →+*
      Localization.Away (X k * N : MvPolynomial I ℤ) := IsLocalization.Away.lift _ hunit
  have hE : ∀ r, E (algebraMap (MvPolynomial I ℤ) _ r) = e0 r :=
    IsLocalization.Away.lift_eq _ hunit
  have hEt : E t = algebraMap (MvPolynomial I ℤ) _ (X k) := by
    have e := congrArg E htX
    rw [map_mul, hE, hE, e0Xk, e0N] at e
    refine ht.mul_left_inj.1 ?_
    rw [e, ← htX, mul_comm t]
  have hEE : E.comp E = RingHom.id _ := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (X k * N : MvPolynomial I ℤ))
      (MvPolynomial.ringHom_ext (fun r => RingHom.congr_fun (RingHom.ext_int
        (((E.comp E).comp (algebraMap (MvPolynomial I ℤ) _)).comp C)
        (((RingHom.id _).comp (algebraMap (MvPolynomial I ℤ) _)).comp C)) r) fun j => ?_)
    simp only [RingHom.comp_apply, RingHom.id_apply]
    by_cases hj : j = k
    · subst hj
      rw [hE, e0Xk, hEt]
    · rw [hE, e0X j hj, hE, e0X j hj]
  have hEinj : Function.Injective E :=
    Function.LeftInverse.injective (g := E) fun y => RingHom.congr_fun hEE y
  have hxF : IsUnit (algebraMap (MvPolynomial I ℤ) (FractionRing (MvPolynomial I ℤ))
      (X k * N)) :=
    isUnit_iff_ne_zero.2 ((map_ne_zero_iff _
      (IsFractionRing.injective (MvPolynomial I ℤ) (FractionRing (MvPolynomial I ℤ)))).2 hx)
  let lF : Localization.Away (X k * N : MvPolynomial I ℤ) →+*
      FractionRing (MvPolynomial I ℤ) :=
    IsLocalization.Away.lift _ hxF
  have hlF : ∀ r, lF (algebraMap (MvPolynomial I ℤ) _ r) =
      algebraMap (MvPolynomial I ℤ) (FractionRing (MvPolynomial I ℤ)) r :=
    IsLocalization.Away.lift_eq _ hxF
  have hlFinj : Function.Injective lF := by
    refine (injective_iff_map_eq_zero lF).2 fun a ha => ?_
    obtain ⟨⟨r, m⟩, rfl⟩ :=
      IsLocalization.mk'_surjective (Submonoid.powers (X k * N : MvPolynomial I ℤ)) a
    have e := congrArg lF
      (IsLocalization.mk'_spec (Localization.Away (X k * N : MvPolynomial I ℤ)) r m)
    rw [map_mul, ha, zero_mul, hlF] at e
    have hr : r = 0 := IsFractionRing.injective (MvPolynomial I ℤ)
      (FractionRing (MvPolynomial I ℤ)) (by rw [← e, map_zero])
    simp [hr]
  have hcomp : (aeval (R := ℤ) (Function.update
      (fun j => algebraMap (MvPolynomial I ℤ) (FractionRing (MvPolynomial I ℤ)) (X j)) k
      (algebraMap (MvPolynomial I ℤ) (FractionRing (MvPolynomial I ℤ)) N /
        algebraMap (MvPolynomial I ℤ) (FractionRing (MvPolynomial I ℤ)) (X k)))).toRingHom =
      lF.comp (E.comp (algebraMap (MvPolynomial I ℤ) _)) := by
    refine MvPolynomial.ringHom_ext (fun r => RingHom.congr_fun (RingHom.ext_int
      ((aeval (R := ℤ) (Function.update
        (fun j => algebraMap (MvPolynomial I ℤ) (FractionRing (MvPolynomial I ℤ)) (X j)) k
        (algebraMap (MvPolynomial I ℤ) (FractionRing (MvPolynomial I ℤ)) N /
          algebraMap (MvPolynomial I ℤ) (FractionRing (MvPolynomial I ℤ))
            (X k)))).toRingHom.comp C)
        ((lF.comp (E.comp (algebraMap (MvPolynomial I ℤ) _))).comp C)) r) fun j => ?_
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, RingHom.comp_apply]
    by_cases hj : j = k
    · subst hj
      rw [Function.update_self, hE, e0Xk, htdef, map_mul, hlF, div_eq_mul_inv]
      congr 1
      refine (eq_inv_of_mul_eq_one_left ?_).symm
      rw [← hlF, ← map_mul, IsUnit.val_inv_mul, map_one]
    · rw [Function.update_of_ne hj, hE, e0X j hj, hlF]
  intro p q hpq
  have e1 := RingHom.congr_fun hcomp p
  have e2 := RingHom.congr_fun hcomp q
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.comp_apply] at e1 e2
  rw [e1, e2] at hpq
  exact hRL (hEinj (hlFinj hpq))

omit [Fintype I] [DecidableEq I] in
theorem aeval_algebraMap_X (p : MvPolynomial I ℤ) :
    aeval (fun j => algebraMap (MvPolynomial I ℤ) (FractionRing (MvPolynomial I ℤ)) (X j)) p =
      algebraMap (MvPolynomial I ℤ) (FractionRing (MvPolynomial I ℤ)) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, IsScalarTower.algebraMap_apply ℤ (MvPolynomial I ℤ) _ a]
    rfl
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, hp, aeval_X]

omit [Fintype I] in
theorem rename_prod_X_pow [Fintype I] {k : I} (e : I → ℕ) (he : e k = 0) :
    rename Subtype.val (∏ b : {j // j ≠ k}, (X b : MvPolynomial {j // j ≠ k} ℤ) ^ e b) =
      ∏ b : I, (X b : MvPolynomial I ℤ) ^ e b := by
  classical
  rw [map_prod, ← Fintype.prod_subtype_mul_prod_subtype (fun j => j ≠ k)]
  simp only [map_pow, rename_X]
  rw [Finset.prod_eq_one (s := Finset.univ) (f := fun b : {j // ¬ j ≠ k} => (X (b : I) :
    MvPolynomial I ℤ) ^ e b) fun b _ => by rw [not_not.1 b.2, he, pow_zero], mul_one]

theorem injective_aeval_genericA (w : s.Simplex) :
    Function.Injective (aeval (R := ℤ) fun j => s.genericAAssignment (s.vertex w j)) := by
  refine s.mutationCoxeterMatrix.toCoxeterSystem.simple_induction_right
    (p := fun w => Function.Injective (aeval (R := ℤ) fun j =>
      s.genericAAssignment (s.vertex w j))) w ?_ fun w k ih => ?_
  · have hf : (fun j => s.genericAAssignment (s.vertex 1 j)) = fun j =>
        algebraMap (MvPolynomial I ℤ) (FractionRing (MvPolynomial I ℤ)) (X j) :=
      funext s.genericAAssignment_spec.1.2
    show Function.Injective (aeval (R := ℤ) fun j => s.genericAAssignment (s.vertex 1 j))
    rw [hf]
    intro p q h
    rw [aeval_algebraMap_X, aeval_algebraMap_X] at h
    exact IsFractionRing.injective _ _ h
  · rw [CoxeterMatrix.toCoxeterSystem_simple]
    set e : I → ℕ := fun b => ⌊s.exchangeMatrixAt w k b⌋.toNat
    set f : I → ℕ := fun b => (-⌊s.exchangeMatrixAt w k b⌋).toNat
    have hkk : s.exchangeMatrixAt w k k = 0 := s.exchangeMatrixAt_diag w k
    have he : e k = 0 := by simp [e, hkk]
    have hf : f k = 0 := by simp [f, hkk]
    set N : MvPolynomial I ℤ := ∏ b, X b ^ e b + ∏ b, X b ^ f b with hNdef
    have hN : N ≠ 0 := by
      intro h0
      have := congrArg (MvPolynomial.eval fun _ => (1 : ℤ)) h0
      simp [hNdef] at this
    have hNk : ∃ N' : MvPolynomial {j // j ≠ (k : I)} ℤ, rename Subtype.val N' = N :=
      ⟨∏ b : {j // j ≠ (k : I)}, X b ^ e b + ∏ b : {j // j ≠ (k : I)}, X b ^ f b, by
        rw [map_add, rename_prod_X_pow e he, rename_prod_X_pow f hf]⟩
    set ψ := IsFractionRing.lift (K := FractionRing (MvPolynomial I ℤ)) ih
    have hψ : ∀ p, ψ (algebraMap _ _ p) =
        aeval (fun j => s.genericAAssignment (s.vertex w j)) p :=
      IsFractionRing.lift_algebraMap ih
    have hA := s.genericAAssignment_spec.1.1
    have hcomp : ∀ p, aeval (R := ℤ) (fun j => s.genericAAssignment
        (s.vertex (w * s.mutationCoxeterMatrix.simple k) j)) p =
        ψ (aeval (R := ℤ) (Function.update
          (fun j => algebraMap (MvPolynomial I ℤ) (FractionRing (MvPolynomial I ℤ)) (X j)) k
          (algebraMap (MvPolynomial I ℤ) (FractionRing (MvPolynomial I ℤ)) N /
            algebraMap (MvPolynomial I ℤ) (FractionRing (MvPolynomial I ℤ)) (X k))) p) := by
      intro p
      let F1 := (aeval (R := ℤ) (fun j => s.genericAAssignment
          (s.vertex (w * s.mutationCoxeterMatrix.simple k) j))).toRingHom
      let G1 := ψ.comp (aeval (R := ℤ) (Function.update
          (fun j => algebraMap (MvPolynomial I ℤ) (FractionRing (MvPolynomial I ℤ)) (X j)) k
          (algebraMap (MvPolynomial I ℤ) (FractionRing (MvPolynomial I ℤ)) N /
            algebraMap (MvPolynomial I ℤ) (FractionRing (MvPolynomial I ℤ)) (X k)))).toRingHom
      have h := MvPolynomial.ringHom_ext (f := F1) (g := G1)
        (fun r => RingHom.congr_fun (RingHom.ext_int (F1.comp C) (G1.comp C)) r) fun j => ?_
      · exact RingHom.congr_fun h p
      · simp only [F1, G1, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X,
          RingHom.comp_apply]
        by_cases hj : j = k
        · subst hj
          rw [Function.update_self, map_div₀, hψ, hψ, aeval_X]
          have hlaw := hA.2 w k
          rw [eq_div_iff (hA.1 _), hlaw, hNdef, map_add, map_prod, map_prod]
          simp only [map_pow, aeval_X, e, f]
        · rw [Function.update_of_ne hj, hψ, aeval_X, vertex_mul_simple_of_ne s w k hj]
    intro p q hpq
    rw [hcomp, hcomp] at hpq
    exact injective_aeval_update_div hN hNk (RingHom.injective ψ hpq)

theorem exists_specialisationA (d : s.exchangeStabilizer) :
    ∃ ψ : FractionRing (MvPolynomial I ℤ) →+* FractionRing (MvPolynomial I ℤ), ∀ j,
      ψ (algebraMap _ _ (X (R := ℤ) j)) =
        s.genericAAssignment (s.vertex (transportSimplex d 1) (decorationPerm d j)) :=
  ⟨(IsFractionRing.lift (K := FractionRing (MvPolynomial I ℤ))
      (s.injective_aeval_genericA (transportSimplex d 1))).comp
      (relabelField I (decorationPerm d)).toRingHom, fun j => by
    rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, relabelField_X,
      IsFractionRing.lift_algebraMap]
    exact aeval_X _ _⟩

theorem normal_coordinateStabilizerA :
    (s.coordinateStabilizerA.subgroupOf s.exchangeStabilizer).Normal :=
  normal_coordinateStabilizerA_of fun d =>
    let ⟨ψ, hψ⟩ := s.exists_specialisationA d
    ⟨ψ, genericAAssignment_comp_transport_eq_map d ψ hψ⟩

end Independence

end ClusterEnsemble.Seed
