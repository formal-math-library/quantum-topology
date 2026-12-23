import Canon.Lemmas.StringNet.SphereSpace

/-!
# The evaluation of coloured graphs on the sphere

In a spherical fusion category a coloured graph on the sphere has a number, its evaluation. For
graphs dual to a cell decomposition of the sphere, written in the normal form of
`StringNet.Graph`, the evaluation is the coefficient of the class of the graph on the class of
the empty graph: the string-net space of the sphere is one-dimensional.

## Main definitions

* `StringNet.emptyNet`: the class of the empty graph, as a graph with unit strands.
* `StringNet.sphereEvaluation`: the evaluation on the string-net space of the sphere.
* `StringNet.graphEvaluation`: the evaluation as a multilinear function of the colours of the
  vertices.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat

section Empty

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A signed strand coloured by the unit object is the unit object. -/
noncomputable def signedUnitIso : ∀ b : Bool, signed b (𝟙_ C) ≅ 𝟙_ C
  | true => Iso.refl _
  | false => unitDualIso C

/-- A product of signed strands coloured by the unit object is the unit object. -/
noncomputable def unitWordIso {D : Type t} (s : D → Bool) :
    ∀ l : List D, listObj (fun d => signed (s d) (𝟙_ C)) l ≅ 𝟙_ C
  | [] => Iso.refl _
  | d :: l => (signedUnitIso (s d) ⊗ᵢ unitWordIso s l) ≪≫ λ_ _

end Empty

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D)

/-- The class of the empty graph on the surface without the vertices of `M`: every strand is
coloured by the unit object and every vertex by the canonical isomorphism. -/
noncomputable def emptyNet : space k C M o base :=
  mk k M o base (fun _ => 𝟙_ C) fun f => (unitWordIso o.1 (walk M (base f))).inv

section Sphere

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type} [Finite D] (M : CombinatorialMapB D V E F)

omit [IsAlgClosed k] [IsSpherical C] in
/-- The empty graph is a trivial net. -/
theorem isTrivialNet_emptyNet (o : Orientation M) (base : F → D) :
    IsTrivialNet k M o base (emptyNet k (C := C) M o base) :=
  ⟨fun _ => 𝟙_ C, fun f => (unitWordIso o.1 (walk M (base f))).inv, 1, fun _ => ⟨Iso.refl _⟩,
    fun f h => by
      have := IsFusion.simple_unit k C
      have h' := congrArg (· ≫ (unitWordIso (C := C) o.1 (walk M (base f))).hom) h
      simp only [Iso.inv_hom_id, Limits.zero_comp] at h'
      exact id_nonzero (𝟙_ C) h',
    one_ne_zero, (one_smul k _).symm⟩

/-- The evaluation `⟨Γ⟩` of coloured graphs on the sphere, for a spherical fusion category `C`
over an algebraically closed field `k` of characteristic zero and a cell decomposition `M` of
the sphere: the only linear functional on the string-net space of the closed surface of `M` with
value `1` at the empty graph. It gives a coloured graph the number by which its class is that
multiple of the empty graph.

See more: kirillov-string-net-turaev-viro p.9
See more: kirillov-string-net-turaev-viro p.6
See more: kirillov-string-net-turaev-viro p.5
Convention: `S²` is identified with `k` by the empty graph at `1`; a planar graph is a graph on `S²` dual to a cell decomposition, one vertex in each face, its legs in the counterclockwise order of the walk along the face. -/
noncomputable def sphereEvaluation (hM : M.HasGenus 0) (o : Orientation M)
    (base : {b : F → D // ∀ f, M.face (b f) = f}) :
    closedSpace k C M o base.1 →ₗ[k] k :=
  (Classical.indefiniteDescription
    (fun φ : closedSpace k C M o base.1 →ₗ[k] k =>
      φ (toClosed k C M o base.1 (emptyNet k (C := C) M o base.1)) = 1)
    (existsUnique_sphereFunctional k hM
      (isTrivialNet_emptyNet k (C := C) M o base.1)).exists).1

/-- The evaluation of the graph dual to `M` with the colours `X` on its strands, as a multilinear
function of the colours of its vertices. -/
noncomputable def graphEvaluation (hM : M.HasGenus 0) (o : Orientation M)
    (base : {b : F → D // ∀ f, M.face (b f) = f}) (X : E → C) :
    MultilinearMap k (fun f : F => (𝟙_ C ⟶ boundaryWord M o base.1 X f)) k :=
  (sphereEvaluation k M hM o base ∘ₗ toClosed k C M o base.1).compMultilinearMap
    (mkMultilinear k M o base.1 X)

end Sphere

end StringNet
