import Canon.FactorizationHomology.FramedOperad

/-!
# Framed discs in a framed manifold

The open unit disc `D` of `ℝⁿ`, with its standard framing, is a framed manifold. The framed
embeddings of `k` discs in a framed manifold form a space, on which the framed embeddings of discs
in discs act. It is taken inside the topological category `FactorizationHomology.FrFam n` of finite
families of framed manifolds, where an embedding carries a homotopy of framings.

## Main definitions

* `Published3.openDisc n`, `Published3.discFamily n k`: the disc, and the family of `k` discs.
* `Published3.FramedEmbeddings X Y`: the space of framed embeddings of the members of a family `X`
  in those of a family `Y`, with `Published3.FramedEmbeddings.comp`, their composition.
* `Published3.framedDiscSpace M k`: the simplicial set of framed embeddings of `k` discs in `M`.
* `Published3.framedDiscsIn M k V`: the part of those with images in the subset `V` of `M`.
-/

universe w

noncomputable section

namespace Published3

open CategoryTheory FactorizationHomology

variable {n : ℕ}

/-- The **open unit disc** `D` of `ℝⁿ` with its standard framing, as a framed manifold.

See more: lurie-classification-tft-cobordism-hypothesis p.89
See more: lurie-classification-tft-cobordism-hypothesis p.90 -/
def openDisc (n : ℕ) : FramedManifold n :=
  (FramedManifold.lin (1 : GLn n)).restrict {y | ‖WithLp.toLp 2 y.2‖ < 1}
    (isOpen_lt ((PiLp.continuous_toLp 2 _).comp continuous_snd).norm continuous_const)

/-- The family of `k` copies of the open unit disc of `ℝⁿ`. -/
abbrev discFamily (n k : ℕ) : FrFam.{w} n :=
  FrFam.of fun _ : Fin k => Sum.inr (openDisc n)

/-- The space of **framed embeddings** of the framed manifolds of the family `X` in those of the
family `Y`: every member of `X` is embedded in a member of `Y`, with a homotopy from its framing to
the one pulled back along the embedding, and the images of different members are disjoint.

See more: lurie-classification-tft-cobordism-hypothesis p.90
Convention: these are the morphisms of the category `FrFam n` of families and framed embeddings that send no member to the base point. -/
def FramedEmbeddings (X Y : FrFam.{w} n) : Type :=
  {f : X ⟶ Y // ∀ i, FrFam.Hom.index f i ≠ none}

namespace FramedEmbeddings

instance (X Y : FrFam.{w} n) : TopologicalSpace (FramedEmbeddings X Y) :=
  instTopologicalSpaceSubtype

/-- The **composition** of framed embeddings, as a continuous map. For discs in discs and discs in a
framed manifold it gives framed embeddings of discs in the manifold.

See more: lurie-classification-tft-cobordism-hypothesis p.90 -/
def comp (X Y Z : FrFam.{w} n) :
    C(FramedEmbeddings X Y × FramedEmbeddings Y Z, FramedEmbeddings X Z) where
  toFun p := ⟨p.1.1 ≫ p.2.1, fun i h => by
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (p.1.2 i)
    have h' : (FrFam.Hom.index p.1.1 i).bind (FrFam.Hom.index p.2.1) = none :=
      (FrFam.Slot.index_comp p.2.1.1 (p.1.1.1 i)).symm.trans h
    rw [hj] at h'
    exact p.2.2 j h'⟩
  continuous_toFun := Continuous.subtype_mk ((FrFam.continuous_comp X Y Z).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))) _

end FramedEmbeddings

/-- The **space of framed embeddings of `k` discs** in the framed manifold `M`, as a simplicial set:
an `l`-simplex is a continuous family, over the standard simplex of dimension `l`, of framed
embeddings in `M` of the disjoint union of `k` open unit discs.

See more: lurie-classification-tft-cobordism-hypothesis p.90 -/
def framedDiscSpace (M : FramedManifold n) (k : ℕ) : SSet.{0} :=
  TopCat.toSSet.obj (TopCat.of (FramedEmbeddings (discFamily.{0} n k) (FrFam.single (Sum.inr M))))

/-- The part of the space of framed embeddings of `k` discs in `M` formed by the embeddings whose
image lies in the subset `V` of `M`. For an open subset `V` it is the space of framed embeddings of
`k` discs in `V`.

See more: standard textbooks -/
def framedDiscsIn (M : FramedManifold n) (k : ℕ) (V : Set M.support) :
    (framedDiscSpace M k).Subcomplex where
  obj d := {s | ∀ t i j e, (TopCat.toSSetObjEquiv _ d s t).1.1 i = Sum.inr ⟨j, e⟩ →
    ∀ p, e.map p ∈ V}
  map _ _ hs _ := hs _

end Published3
