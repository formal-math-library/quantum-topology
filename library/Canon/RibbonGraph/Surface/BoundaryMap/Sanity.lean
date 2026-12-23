import Canon.RibbonGraph.Surface.BoundaryMap
import Canon.Lemmas.RibbonGraph.Surface.BoundaryMap
import Canon.Lemmas.RibbonGraph.Surface.PlaneMaps

/-!
# Tests for the image of a boundary under an embedding of surfaces

* The points of the image: a point at `x` framed by `v`, of colour `X` and direction `ε`, goes
  to the point at `f x` framed by the image of `v` under the differential, of the same colour
  and direction, and the image has no other points; the positions of the image are the images
  of the positions; the image has as many points as the boundary, and is empty exactly when
  the boundary is; boundaries with the same image are equal.
* Single points: the image of the boundary with one point is the boundary with the one image
  point, and not the same point with the direction reversed.
* Identities and composites: the image under the identity is the boundary, over the same
  surface or over a larger one, and the image of an image is the image under the composite.
* The plane: a translation keeps the framing vector and a dilation multiplies it by its ratio,
  so that the image under the dilation with ratio `2` is not the moved point with its old
  framing; the image of a boundary over the square under an embedding of the square into a
  surface is the image of the boundary that it is over the open square.
* Embeddings: a map whose differential has a positive determinant at a point, as for an
  orientation-preserving embedding, has an injective differential there.
-/

namespace RibbonGraphB

namespace SurfaceBoundary

open Set Bundle TopologicalSpace
open scoped ContDiff Manifold

universe u

variable {C : Type u} {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace (ℝ × ℝ) P] {U : Opens M}

/-! ### The points of the image -/

/-- Each point is moved by the map and its framing by the differential, and its colour and its
direction are kept: if the boundary has the point at `x` framed by `v`, of colour `X` and
direction `ε`, its image has the point at `f x` framed by the image of `v` under the
differential of `f` at `x`, of colour `X` and direction `ε`. -/
theorem mem_map_of_mem (A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) (f : M → N) (V : Opens N)
    (hV : ∀ p ∈ U, f p ∈ V) (hinj : InjOn f U)
    (hd : ∀ p ∈ U, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p))
    (x : M) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) x) (X : C) (ε : Bool)
    (h : ((⟨x, v⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M), X, ε) ∈ A.pts) :
    ((⟨f x, mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f x v⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) N), X, ε) ∈
      (A.map f V hV hinj hd).pts :=
  ⟨_, h, rfl⟩

/-- The image has no other points: each of its points is the image of a point of the boundary,
moved by the map, framed by the differential, with the colour and the direction of that
point. -/
theorem exists_of_mem_map (A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) (f : M → N) (V : Opens N)
    (hV : ∀ p ∈ U, f p ∈ V) (hinj : InjOn f U)
    (hd : ∀ p ∈ U, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p))
    (b : TangentBundle 𝓘(ℝ, ℝ × ℝ) N × C × Bool) (hb : b ∈ (A.map f V hV hinj hd).pts) :
    ∃ a ∈ A.pts, b.1 = ⟨f a.1.proj, mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f a.1.proj a.1.snd⟩ ∧
      b.2 = a.2 := by
  obtain ⟨a, ha, rfl⟩ := hb
  exact ⟨a, ha, rfl, rfl⟩

/-- The positions of the points of the image are the images of the positions of the points. -/
theorem image_proj_map_pts (A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) (f : M → N) (V : Opens N)
    (hV : ∀ p ∈ U, f p ∈ V) (hinj : InjOn f U)
    (hd : ∀ p ∈ U, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p)) :
    (fun b : TangentBundle 𝓘(ℝ, ℝ × ℝ) N × C × Bool => b.1.proj) '' (A.map f V hV hinj hd).pts =
      f '' ((fun a : TangentBundle 𝓘(ℝ, ℝ × ℝ) M × C × Bool => a.1.proj) '' A.pts) :=
  A.image_proj_map f V hV hinj hd

/-- The image of a boundary has as many points as the boundary: distinct points stay
distinct. -/
theorem ncard_map_pts (A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) (f : M → N) (V : Opens N)
    (hV : ∀ p ∈ U, f p ∈ V) (hinj : InjOn f U)
    (hd : ∀ p ∈ U, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p)) :
    (A.map f V hV hinj hd).pts.ncard = A.pts.ncard :=
  A.ncard_map f V hV hinj hd

/-- The image of a boundary is empty exactly when the boundary is. -/
theorem map_pts_eq_empty_iff (A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) (f : M → N) (V : Opens N)
    (hV : ∀ p ∈ U, f p ∈ V) (hinj : InjOn f U)
    (hd : ∀ p ∈ U, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p)) :
    (A.map f V hV hinj hd).pts = ∅ ↔ A.pts = ∅ :=
  image_eq_empty

/-- Boundaries with the same image under an embedding are equal. -/
theorem eq_of_map_eq {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (f : M → N) (V : Opens N)
    (hV : ∀ p ∈ U, f p ∈ V) (hinj : InjOn f U)
    (hd : ∀ p ∈ U, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p))
    (h : A.map f V hV hinj hd = B.map f V hV hinj hd) : A = B :=
  map_injective f V hV hinj hd h

/-! ### Single points -/

/-- The image of the boundary with the single point framed by the tangent vector `ξ` is the
boundary with the single point framed by the image of `ξ` under the tangent map, of the same
colour and direction. -/
theorem map_single_eq (ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M) (hξ : ξ.proj ∈ U) (hv : ξ.snd ≠ 0)
    (X : C) (ε : Bool) (f : M → N) (V : Opens N) (hV : ∀ p ∈ U, f p ∈ V) (hinj : InjOn f U)
    (hd : ∀ p ∈ U, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p)) :
    (single U ξ hξ hv X ε).map f V hV hinj hd =
      single V (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f ξ) (hV _ hξ)
        ((map_ne_zero_iff _ (hd _ hξ)).2 hv) X ε :=
  map_single ξ hξ hv X ε f V hV hinj hd

/-- The image of a point is not that point with its direction reversed. -/
theorem reversed_notMem_map_single (ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M) (hξ : ξ.proj ∈ U)
    (hv : ξ.snd ≠ 0) (X : C) (ε : Bool) (f : M → N) (V : Opens N) (hV : ∀ p ∈ U, f p ∈ V)
    (hinj : InjOn f U)
    (hd : ∀ p ∈ U, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p)) :
    (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f ξ, X, !ε) ∉
      ((single U ξ hξ hv X ε).map f V hV hinj hd).pts := by
  rw [map_single]
  intro h
  have h1 : (!ε) = ε := congrArg (fun z : TangentBundle 𝓘(ℝ, ℝ × ℝ) N × C × Bool => z.2.2) h
  cases ε <;> simp at h1

/-! ### Identities and composites -/

/-- The image of a boundary under the identity has the points of the boundary. -/
theorem map_id_pts (A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) (V : Opens M)
    (hV : ∀ p ∈ U, id p ∈ V) (hinj : InjOn (id : M → M) U)
    (hd : ∀ p ∈ U, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (id : M → M) p)) :
    (A.map id V hV hinj hd).pts = A.pts :=
  A.map_id V hV hinj hd

/-- The image of a boundary over `U` under the identity, over a larger open subset `V`, is the
boundary read over `V`. -/
theorem map_id_eq (A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) {V : Opens M} (h : U ≤ V)
    (hV : ∀ p ∈ U, id p ∈ V) (hinj : InjOn (id : M → M) U)
    (hd : ∀ p ∈ U, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (id : M → M) p)) :
    A.map id V hV hinj hd = A.inclusion h :=
  A.map_id_eq_inclusion h hV hinj hd

/-- The image of the image of a boundary is its image under the composite. -/
theorem map_map_eq (A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) (f : M → N) (V : Opens N)
    (hV : ∀ p ∈ U, f p ∈ V) (hinj : InjOn f U)
    (hd : ∀ p ∈ U, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p))
    (g : N → P) (W : Opens P) (hW : ∀ p ∈ V, g p ∈ W) (hinj' : InjOn g V)
    (hd' : ∀ p ∈ V, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) g p))
    (hf : ∀ p ∈ U, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p)
    (hg : ∀ p ∈ V, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) g p)
    (hW' : ∀ p ∈ U, (g ∘ f) p ∈ W) (hinj'' : InjOn (g ∘ f) U)
    (hd'' : ∀ p ∈ U, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (g ∘ f) p)) :
    (A.map f V hV hinj hd).map g W hW hinj' hd' = A.map (g ∘ f) W hW' hinj'' hd'' :=
  A.map_map f V hV hinj hd g W hW hinj' hd' hf hg hW' hinj'' hd''

/-! ### The plane -/

/-- A translation of the plane is injective and its differentials are injective: the image of
a boundary under it is defined. -/
theorem translation_injective (a : ℝ × ℝ) (U : Opens (ℝ × ℝ)) :
    InjOn (fun q : ℝ × ℝ => q + a) U ∧ ∀ p ∈ U, Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q : ℝ × ℝ => q + a) p) :=
  ⟨(add_left_injective a).injOn, fun p _ =>
    injective_of_det_pos (det_mfderiv_add_const_plane_pos a p)⟩

/-- A translation of the plane moves a point and keeps its framing vector: the image of the
point at `p` framed by `v` is the point at `p + a` framed by `v`. -/
theorem map_translation_single (a p v : ℝ × ℝ) (hv : v ≠ 0) (X : C) (ε : Bool)
    (U V : Opens (ℝ × ℝ)) (hp : p ∈ U) (hV : ∀ q ∈ U, q + a ∈ V)
    (hinj : InjOn (fun q : ℝ × ℝ => q + a) U)
    (hd : ∀ p ∈ U, Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q : ℝ × ℝ => q + a) p)) :
    (single U (⟨p, v⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) hp hv X ε).map
        (fun q : ℝ × ℝ => q + a) V hV hinj hd =
      single V (⟨p + a, v⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) (hV p hp) hv X ε :=
  map_single_add_const a p v hv X ε U V hp hV hinj hd

/-- The dilation of the plane with a non-zero ratio is injective and its differentials are
injective: the image of a boundary under it is defined. -/
theorem dilation_injective (c : ℝ) (hc : c ≠ 0) (U : Opens (ℝ × ℝ)) :
    InjOn (fun q : ℝ × ℝ => c • q) U ∧ ∀ p ∈ U, Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q : ℝ × ℝ => c • q) p) :=
  ⟨(smul_right_injective (ℝ × ℝ) hc).injOn, fun p _ =>
    injective_of_det_pos (det_mfderiv_const_smul_plane_pos hc p)⟩

/-- The framing is carried by the differential: the image of the point at `p` framed by `v`
under the dilation of the plane with ratio `c` is the point at `c • p` framed by `c • v`. -/
theorem map_dilation_single (c : ℝ) (p v : ℝ × ℝ) (hv : v ≠ 0) (hcv : c • v ≠ 0) (X : C)
    (ε : Bool) (U V : Opens (ℝ × ℝ)) (hp : p ∈ U) (hV : ∀ q ∈ U, c • q ∈ V)
    (hinj : InjOn (fun q : ℝ × ℝ => c • q) U)
    (hd : ∀ p ∈ U, Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q : ℝ × ℝ => c • q) p)) :
    (single U (⟨p, v⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) hp hv X ε).map
        (fun q : ℝ × ℝ => c • q) V hV hinj hd =
      single V (⟨c • p, c • v⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) (hV p hp) hcv X ε :=
  map_single_const_smul c p v hv hcv X ε U V hp hV hinj hd

/-- The image of a framed point under the dilation of the plane with ratio `2` is not the moved
point with its old framing vector. -/
theorem old_framing_notMem_map_dilation (p v : ℝ × ℝ) (hv : v ≠ 0) (X : C) (ε : Bool)
    (U V : Opens (ℝ × ℝ)) (hp : p ∈ U) (hV : ∀ q ∈ U, (2 : ℝ) • q ∈ V)
    (hinj : InjOn (fun q : ℝ × ℝ => (2 : ℝ) • q) U)
    (hd : ∀ p ∈ U, Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q : ℝ × ℝ => (2 : ℝ) • q) p)) :
    ((⟨(2 : ℝ) • p, v⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), X, ε) ∉
      ((single U (⟨p, v⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) hp hv X ε).map
        (fun q : ℝ × ℝ => (2 : ℝ) • q) V hV hinj hd).pts := by
  intro h
  have e := congrArg SurfaceBoundary.pts (map_single_const_smul 2 p v hv
    (smul_ne_zero two_ne_zero hv) X ε U V hp hV hinj hd)
  rw [e] at h
  have h1 : (⟨(2 : ℝ) • p, v⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) = ⟨(2 : ℝ) • p, (2 : ℝ) • v⟩ :=
    congrArg (fun z : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) × C × Bool => z.1) h
  have h2 : v = (2 : ℝ) • v := eq_of_heq (TotalSpace.mk.inj h1).2
  have h3 : (2 : ℝ) • v - v = 0 := by rw [← h2, sub_self]
  have h4 : (2 : ℝ) • v - v = v := by rw [two_smul, add_sub_cancel_right]
  exact hv (h4.symm.trans h3)

/-- The image of a boundary over the square under an embedding of the square into a surface is
the image of the boundary over the open square of the plane that it is. -/
theorem toSurface_map_eq (A : Boundary C) (f : ℝ × ℝ → M) (U : Opens M)
    (hU : ∀ p ∈ openSquare, f p ∈ U) (hinj : InjOn f openSquare)
    (hd : ∀ p ∈ openSquare, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p)) :
    A.toSurface.map f U hU hinj hd = A.mapSurface 𝓘(ℝ, ℝ × ℝ) f U hU hinj hd :=
  A.toSurface_map f U hU hinj hd

/-! ### Embeddings -/

/-- A map of surfaces whose differential at a point has a positive determinant, as for an
orientation-preserving embedding, has an injective differential at that point: the image of a
boundary under an orientation-preserving embedding is defined. -/
theorem injective_mfderiv_of_det_pos (f : M → N) (p : M)
    (h : 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p) :=
  injective_of_det_pos h

end SurfaceBoundary

end RibbonGraphB
