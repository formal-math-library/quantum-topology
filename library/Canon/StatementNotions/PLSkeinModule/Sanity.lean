import Canon.Lemmas.FurtherNotions.BlobSkein.EmbeddedBlobs
import Canon.Lemmas.FurtherProofs.BlobGluing.CylinderCollars
import Canon.Lemmas.StatementNotions.PLManifold.Circle
import Canon.Lemmas.StatementNotions.PLSkeinModule.Boundary
import Canon.Lemmas.StatementNotions.PLSkeinModule.Classes
import Canon.StatementNotions.PLBlobComplex.Sanity

/-!
# Tests for skein modules

* For maps to a space, fields with the same class are homotopic relative to the boundary.  The skein
  module of a circle is the free module on the homotopy classes of loops.
* The skein module of a ball consists of the fields modulo the given relations, and is the zeroth
  homology of the blob complex.  That of the empty manifold is free of rank one.
* A chain of degree zero in the blob complex vanishes in the skein module exactly if it is a
  combination of the boundaries of diagrams with one embedded blob; in particular it is a boundary
  then.
-/

noncomputable section

namespace PLBlob.PLSkeinModuleSanity

open Set Function PLFieldsSanity PLLocalRelationsSanity LocalRelations PLTopology

universe w

variable {n : ℕ} {K : Type w} [CommRing K]

section General

variable {S : SystemOfFields (n + 1)} {X : Manifold (n + 1)} (U : LocalRelations S K)
  {c : S.Field X.boundary}

/-- The class of a field: the image of the diagram without blobs. -/
abbrev fieldClass (x : {x : S.Field X // S.bd x = c}) : U.SkeinModule c :=
  U.toSkeinModule c (U.chain {c} (m := 0) .ofIsEmpty x.1 0)

/-- The map from the blob complex takes the diagram without blobs to the class of its field. -/
theorem toSkeinModule_chain (x : {x : S.Field X // S.bd x = c}) :
    U.toSkeinModule c (U.chain {c} (m := 0) .ofIsEmpty x.1 0) =
      (U.relations c).mkQ (.single x 1) := by
  rw [← toSkeinModule_fieldChains, fieldChains, Finsupp.linearCombination_single, one_smul]

theorem fieldClass_eq_iff {x y : {x : S.Field X // S.bd x = c}} :
    fieldClass U x = fieldClass U y ↔ .single x 1 - .single y 1 ∈ U.relations c := by
  rw [fieldClass, fieldClass, toSkeinModule_chain, toSkeinModule_chain]
  exact Submodule.Quotient.eq _

/-- A chain of degree zero is a boundary if its class vanishes. -/
theorem ker_toSkeinModule_le : LinearMap.ker (U.toSkeinModule c).hom ≤
    LinearMap.range ((U.blobComplex {c}).d 1 0).hom := fun x hx => by
  obtain ⟨u, rfl⟩ := (U.fieldChains_bijective c).2 x
  exact map_relations_le (Submodule.mem_map_of_mem ((Submodule.Quotient.mk_eq_zero _).1
    ((toSkeinModule_fieldChains u).symm.trans hx)))

/-- **Boundaries vanish in the skein module**: on any manifold the boundary of a diagram with one
blob vanishes, whatever the label of the blob, if the blob is embedded and its complement is a
manifold `R` on which the field restricts. -/
theorem toSkeinModule_d_chain_eq_zero {A : Fin 1 ↪ Blob X} {x : {x : S.Field X // S.bd x = c}}
    {v : ∀ b : Blob X, S.Field b.ball →₀ K}
    (hx : U.IsDiagram {c} (SignedTuples.entries A) x.1 v) {R M : Manifold (n + 1)}
    {i : (A 0).ball → M} {j : R → M} {g : Gluing M X} (hij : Manifold.IsSum i j)
    (hi : g.proj ∘ i = (A 0).map) (hA : Injective (A 0).map) (hj : Injective (g.proj ∘ j))
    {r : S.Field R} (hr : S.Restricts (g.proj ∘ j) x.1 r) :
    U.toSkeinModule c ((U.blobComplex {c}).d 1 0 (U.chain {c} A x.1 v)) = 0 :=
  U.toSkeinModule_d_chain hx hij hi hA hj hr

/-- **The skein module as a quotient of chains**: the kernel of the quotient map is spanned by the
boundaries of the diagrams with one embedded blob. -/
theorem ker_toSkeinModule_eq_span : LinearMap.ker (U.toSkeinModule c).hom =
    .span K {z | ∃ (A : Fin 1 ↪ Blob X) (x : {x : S.Field X // S.bd x = c})
      (v : ∀ b : Blob X, S.Field b.ball →₀ K) (R M : Manifold (n + 1)) (i : (A 0).ball → M)
      (j : R → M) (g : Gluing M X) (r : S.Field R),
        U.IsDiagram {c} (SignedTuples.entries A) x.1 v ∧ Manifold.IsSum i j ∧
        g.proj ∘ i = (A 0).map ∧ Injective (A 0).map ∧ Injective (g.proj ∘ j) ∧
        S.Restricts (g.proj ∘ j) x.1 r ∧
        (U.blobComplex {c}).d 1 0 (U.chain {c} A x.1 v) = z} :=
  U.ker_toSkeinModule c

/-- **The skein module of a ball** consists of the fields modulo the given relations. -/
theorem toSkeinModule_eq_zero_iff (hX : X.IsBall) (u : {x : S.Field X // S.bd x = c} →₀ K) :
    U.toSkeinModule c (U.fieldChains c u) = 0 ↔ u.mapDomain Subtype.val ∈ U.rel X hX c := by
  rw [toSkeinModule_fieldChains]
  refine (Submodule.Quotient.mk_eq_zero _).trans ?_
  rw [relations_eq_comap U hX]
  rfl

/-- **The skein module of a ball is the zeroth homology** of its blob complex: the quotient map
induces an isomorphism from the chains of degree zero modulo boundaries. -/
theorem exists_quotient_boundaries_equiv (hX : X.IsBall) :
    ∃ e : ((U.blobComplex {c}).X 0 ⧸ LinearMap.range ((U.blobComplex {c}).d 1 0).hom) ≃ₗ[K]
      U.SkeinModule c, ∀ z, e (Submodule.Quotient.mk z) = U.toSkeinModule c z :=
  ⟨(Submodule.quotEquivOfEq _ _ (le_antisymm (LinearMap.range_le_ker_iff.2 (congrArg
      ModuleCat.Hom.hom (PLBlobComplexSanity.d_toSkeinModule_of_isBall U hX c)))
        (ker_toSkeinModule_le U))).trans ((U.toSkeinModule c).hom.quotKerEquivOfSurjective
          (PLBlobComplexSanity.ker_toSkeinModule U c).1), fun _ => rfl⟩

/-- **A field can be changed on an embedded ball**: fields that agree outside the ball have the same
class if their difference on the ball is a local relation. -/
theorem toSkeinModule_chain_eq {M M' : Manifold (n + 1)} {N : Manifold n} {a : M → X} {b : M' → X}
    {s : N → M.boundary} {s' : N → M'.boundary} (h : IsCover a b s s') (hM : M.IsBall)
    {x x' : {x : S.Field X // S.bd x = c}} {y y' : S.Field M} {r : S.Field M'}
    (hy : .single y 1 - .single y' 1 ∈ U.rel M hM (S.bd y)) (hx : S.Restricts a x.1 y)
    (hr : S.Restricts b x.1 r) (hx' : S.Restricts a x'.1 y') (hr' : S.Restricts b x'.1 r) :
    U.toSkeinModule c (U.chain {c} (m := 0) .ofIsEmpty x.1 0) =
      U.toSkeinModule c (U.chain {c} (m := 0) .ofIsEmpty x'.1 0) :=
  (fieldClass_eq_iff U).2 (sub_mem_relations U h hM hy hx hr hx' hr')

/-- **The skein module of the empty manifold** is free of rank one. -/
theorem exists_equiv_of_isEmpty [IsEmpty X] :
    ∃ e : U.SkeinModule c ≃ₗ[K] K, ∀ x, e (fieldClass U x) = 1 := by
  have : IsEmpty X.boundary := ⟨fun b => isEmptyElim (X.incl b)⟩
  have : Subsingleton {x : S.Field X // S.bd x = c} :=
    ⟨fun _ _ => Subtype.ext (SystemOfFields.eq_of_isEmpty _ _)⟩
  obtain ⟨x₀⟩ := S.nonempty_field X le_rfl inferInstance
  refine ⟨(Submodule.quotEquivOfEqBot _ (relations_eq_bot U)).trans
    (Finsupp.uniqueLinearEquiv K K ⟨x₀, SystemOfFields.eq_of_isEmpty _ _⟩), fun x => ?_⟩
  obtain rfl := Subsingleton.elim x ⟨x₀, SystemOfFields.eq_of_isEmpty _ _⟩
  rw [fieldClass, toSkeinModule_chain]
  exact Finsupp.single_eq_same

end General

/-! ### Maps to a space -/

section Maps

variable {T : Type} [TopologicalSpace T] {X : Manifold (n + 1)}
  {c : (maps (n + 1) T).Field X.boundary}

variable (K c) in
/-- Local relations vanish on homotopy classes. -/
theorem relations_le_ker : (homotopyRelations K T).relations c ≤
    LinearMap.ker (Finsupp.lmapDomain K K fun x => Quotient.mk (homotopySetoid T X) x.1) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨B, R, M, i, j, g, hB, b, u, r, glued, hij, -, -, hu, h, rfl⟩
  have key {x} (hx : (maps (n + 1) T).Restricts (g.proj ∘ i) (glued x).1 x) :
      x.1 = (glued x).1.1.comp (.comp ⟨_, g.isPL_proj.continuous⟩ ⟨_, hij.isPL_left.continuous⟩) :=
    ContinuousMap.ext fun p => congrFun hx p
  have h' := (mapDomain_mem hu (fun y => (glued y).1) (fun y _ => (glued y).2)
    fun x hx y hy hxy => ?_).2
  · refine Eq.trans ?_ h'
    exact Finsupp.mapDomain_comp.symm.trans
      (Finsupp.mapDomain_comp (f := fun y => (glued y).1) (g := Quotient.mk (homotopySetoid T X)))
  · replace hxy : x.1.HomotopicRel y.1 (range B.incl) := hxy
    rw [key (h x hx).1, key (h y hy).1] at hxy
    exact GluingSequence.homotopicRel (.glue g (.homeo (.refl _))) (hij.homotopicRel hxy fun p =>
      (congrFun (h x hx).2 p).symm.trans (congrFun (h y hy).2 p))

/-- **Fields with the same class are homotopic** relative to the boundary. -/
theorem homotopicRel_of_fieldClass_eq [Nontrivial K]
    {x y : {x : (maps (n + 1) T).Field X // (maps (n + 1) T).bd x = c}}
    (h : fieldClass (homotopyRelations K T) x = fieldClass (homotopyRelations K T) y) :
    x.1.1.HomotopicRel y.1.1 (range X.incl) := by
  have h := relations_le_ker K c ((fieldClass_eq_iff _).1 h)
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero, Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, Finsupp.mapDomain_single] at h
  exact Quotient.exact (Finsupp.single_left_injective one_ne_zero h)

/-- A homotopy is the composite of two homotopies, which are constant where the function `l` is `0`
and where it is `1`. -/
theorem exists_homotopicRel {Y : Type*} [TopologicalSpace Y] {f g : C(Y, T)} (h : f.Homotopic g)
    (l : C(Y, unitInterval)) :
    ∃ k : C(Y, T), f.HomotopicRel k {y | l y = 0} ∧ k.HomotopicRel g {y | l y = 1} := by
  obtain ⟨H⟩ := h
  have key {f g : C(Y, T)} (H : f.Homotopy g) (l : C(Y, unitInterval)) :
      f.HomotopicRel (H.toContinuousMap.comp (l.prodMk (.id Y))) {y | l y = 0} := by
    refine ⟨⟨⟨H.toContinuousMap.comp ⟨fun p : unitInterval × Y => (p.1 * l p.2, p.2), by fun_prop⟩,
      fun y => ?_, fun y => ?_⟩, fun t y hy => ?_⟩⟩
    · show H (0 * l y, y) = f y
      rw [zero_mul, H.apply_zero]
    · show H (1 * l y, y) = H (l y, y)
      rw [one_mul]
    · show H (t * l y, y) = f y
      rw [show l y = 0 from hy, mul_zero, H.apply_zero]
  refine ⟨_, key H l, ?_⟩
  have h := (key H.symm ⟨fun y => unitInterval.symm (l y), by fun_prop⟩).symm
  have h0 : H.symm.toContinuousMap.comp (.prodMk ⟨fun y => unitInterval.symm (l y), by fun_prop⟩
      (.id Y)) = H.toContinuousMap.comp (l.prodMk (.id Y)) := ContinuousMap.ext fun y => by
    show H (unitInterval.symm (unitInterval.symm (l y)), y) = H (l y, y)
    rw [unitInterval.symm_symm]
  have h1 : {y | unitInterval.symm (l y) = 0} = {y | l y = 1} := Set.ext fun y => by
    simp
  exact h1 ▸ h0 ▸ h

/-- On a closed manifold that is covered by two balls, maps that are homotopic relative to the
boundaries of the balls have the same class. -/
theorem fieldClass_eq_of_isCover [IsEmpty X.boundary] {M M' : Manifold (n + 1)} {N : Manifold n}
    {a : M → X} {b : M' → X} {s : N → M.boundary} {s' : N → M'.boundary} (h : IsCover a b s s')
    (hM : M.IsBall) (hM' : M'.IsBall) {E : Set X} (ha : ∀ m, a (M.incl m) ∈ E)
    (hb : ∀ m, b (M'.incl m) ∈ E)
    {x y : {x : (maps (n + 1) T).Field X // (maps (n + 1) T).bd x = c}}
    (hxy : x.1.1.HomotopicRel y.1.1 E) :
    fieldClass (homotopyRelations K T) x = fieldClass (homotopyRelations K T) y := by
  obtain ⟨H⟩ := hxy
  let A : C(M, X) := ⟨a, h.isPL_left.continuous⟩
  let B : C(M', X) := ⟨b, h.isPL_right.continuous⟩
  let xA : (maps (n + 1) T).Field M := ⟨x.1.1.comp A, le_rfl⟩
  let yA : (maps (n + 1) T).Field M := ⟨y.1.1.comp A, le_rfl⟩
  let xB : (maps (n + 1) T).Field M' := ⟨x.1.1.comp B, le_rfl⟩
  let yB : (maps (n + 1) T).Field M' := ⟨y.1.1.comp B, le_rfl⟩
  have hA : homotopySetoid T M xA yA := ⟨H.toHomotopy.compContinuousMap A, by
    rintro t _ ⟨m, rfl⟩
    exact H.eq_fst t (ha m)⟩
  have hB : homotopySetoid T M' xB yB := ⟨H.toHomotopy.compContinuousMap B, by
    rintro t _ ⟨m, rfl⟩
    exact H.eq_fst t (hb m)⟩
  let q : (maps (n + 1) T).Field N := ⟨yA.1.comp ⟨M.incl ∘ s,
    M.isPL_incl.continuous.comp h.isPL_seam_left.continuous⟩, n.le_succ⟩
  have hq : (maps (n + 1) T).Restricts (M'.incl ∘ s') xB q := funext fun p => by
    show y.1.1 (a (M.incl (s p))) = x.1.1 (b (M'.incl (s' p)))
    rw [← h.apply_eq]
    exact (H.fst_eq_snd (ha (s p))).symm
  obtain ⟨z, hz, hz'⟩ := SystemOfFields.exists_restricts_of_isCover h (x := yA) (y := q) rfl hq
  let z' : {x : (maps (n + 1) T).Field X // (maps (n + 1) T).bd x = c} :=
    ⟨z, SystemOfFields.eq_of_isEmpty _ _⟩
  exact (toSkeinModule_chain_eq (homotopyRelations K T) h hM (x := x) (x' := z') (y := xA)
    (sub_mem_homotopyRel hA) rfl (r := xB) rfl hz hz').trans
      (toSkeinModule_chain_eq (homotopyRelations K T) h.symm hM' (x := z') (x' := y) (y' := yB)
        (sub_mem_homotopyRel hB) hz' hz rfl rfl)

/-- If homotopic maps on a closed manifold have the same class, then the skein module is the free
module on the homotopy classes of maps. -/
theorem exists_equiv [IsEmpty X.boundary]
    (h : ∀ x y : {x : (maps (n + 1) T).Field X // (maps (n + 1) T).bd x = c},
      x.1.1.Homotopic y.1.1 →
        fieldClass (homotopyRelations K T) x = fieldClass (homotopyRelations K T) y) :
    ∃ f : (homotopyRelations K T).SkeinModule c ≃ₗ[K]
      (Quot (ContinuousMap.Homotopic (X := X) (Y := T)) →₀ K),
        ∀ x, f (fieldClass _ x) = .single (Quot.mk _ x.1.1) 1 := by
  refine (exists_quotient_equiv (fun q => ?_) (fun w hw => ?_) fun x y hxy =>
    (fieldClass_eq_iff _).1 (h x y
      (ContinuousMap.Homotopic.equivalence.eqvGen_iff.1 (Quot.eqvGen_exact hxy)))).imp
    fun f hf x => (congrArg f (toSkeinModule_chain _ x)).trans (hf x)
  · obtain ⟨x, rfl⟩ := Quot.exists_rep q
    exact ⟨⟨⟨x, le_rfl⟩, SystemOfFields.eq_of_isEmpty _ _⟩, rfl⟩
  · let π : Quotient (homotopySetoid T X) → Quot ContinuousMap.Homotopic :=
      Quotient.lift (fun x => Quot.mk _ x.1) fun _ _ h => Quot.sound h.homotopic
    have h := congrArg (Finsupp.mapDomain π) (LinearMap.mem_ker.1 (relations_le_ker K c hw))
    rw [Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp, Finsupp.mapDomain_zero] at h
    exact h

variable (K) in
/-- **The skein module of a circle**, for maps to a space, is the free module on the homotopy
classes of loops. -/
theorem exists_equiv_circle {X : Manifold 1} (e : square.boundary.Homeo X)
    (c : (maps 1 T).Field X.boundary) : ∃ f : (homotopyRelations K T).SkeinModule c ≃ₗ[K]
      (Quot (ContinuousMap.Homotopic (X := X) (Y := T)) →₀ K),
        ∀ x, f (fieldClass _ x) = .single (Quot.mk _ x.1.1) 1 := by
  have := PLManifoldSanity.isEmpty_boundary_boundary square
  have : IsEmpty X.boundary := e.boundary.symm.toHomeomorph.toEquiv.isEmpty
  refine exists_equiv fun x y hxy => ?_
  obtain ⟨ρ, l, h0, h1⟩ := square.exists_flip
  obtain ⟨z, hz, hz'⟩ := exists_homotopicRel hxy (l.comp ⟨e.symm, map_continuous e.symm⟩)
  have hI : interval.IsBall := ⟨.refl _⟩
  refine (fieldClass_eq_of_isCover (square.isCover_side e) hI hI
    (y := ⟨⟨z, le_rfl⟩, SystemOfFields.eq_of_isEmpty _ _⟩) (fun p => ?_) (fun p => ?_) hz).trans
      (fieldClass_eq_of_isCover (square.isCover_side (ρ.trans e)) hI hI (fun p => ?_)
        (fun p => ?_) hz')
  exacts [(congrArg l (e.symm_apply_apply _)).trans (h0 _ p),
    (congrArg l (e.symm_apply_apply _)).trans (h0 _ p),
    (congrArg l (e.symm_apply_apply _)).trans (h1 _ p),
    (congrArg l (e.symm_apply_apply _)).trans (h1 _ p)]

end Maps

end PLBlob.PLSkeinModuleSanity

end
