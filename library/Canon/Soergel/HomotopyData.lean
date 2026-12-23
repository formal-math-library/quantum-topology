import Canon.Soergel.Basic

/-!
# Homogeneous maps and homotopy equivalence data for complexes of graded bimodules

* `Soergel.BimoduleComplex.IsBimodHom M N a b f`: the linear map `f` is a map of bimodules of
  bidegree `(a, b)`.
* `Soergel.BimoduleComplex.HtpyData M N`: chain maps in both directions with chosen homotopies.
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- The linear map `f` is a map of bimodules which is homogeneous of bidegree `(a, b)`:
it commutes with the left and right multiplications by the variables and carries the part of
bidegree `(p, q)` into the part of bidegree `(p + a, q + b)`.

See more: standard textbooks
See more: hogancamp-mellit-torus-link-homology p.6
Convention: an element of degree `b` of the hom complex for graded bimodules, with any internal degree `a` allowed (`a = 0` is the source's); `M` is the sum of its terms, so one linear map stands for the components. -/
structure IsBimodHom (M N : BimoduleComplex k n) (a b : ℤ) (f : M.carrier →ₗ[k] N.carrier) :
    Prop where
  xl : ∀ i m, f (M.xl i m) = N.xl i (f m)
  xr : ∀ i m, f (M.xr i m) = N.xr i (f m)
  mem : ∀ p q m, m ∈ M.piece p q → f m ∈ N.piece (p + a) (q + b)

/-- The data of a homotopy equivalence between two complexes of graded bimodules: chain maps
`f : M → N` and `g : N → M` that are degree-preserving bimodule maps, and bimodule maps `h`, `h'`
of homological degree `-1` with `g ∘ f - 1 = d h + h d` and `f ∘ g - 1 = d h' + h' d`.

See more: hogancamp-mellit-torus-link-homology p.6
See more: hogancamp-mellit-torus-link-homology p.9
See more: elias-hogancamp-torus-link-homology p.17
Convention: an isomorphism of the homotopy category given as data: chain maps in both directions with both homotopies chosen. -/
structure HtpyData (M N : BimoduleComplex k n) where
  /-- The chain map `M → N`. -/
  f : M.carrier →ₗ[k] N.carrier
  /-- The chain map `N → M`. -/
  g : N.carrier →ₗ[k] M.carrier
  /-- The homotopy on `M`. -/
  h : M.carrier →ₗ[k] M.carrier
  /-- The homotopy on `N`. -/
  h' : N.carrier →ₗ[k] N.carrier
  hf : IsBimodHom M N 0 0 f
  hg : IsBimodHom N M 0 0 g
  hh : IsBimodHom M M 0 (-1) h
  hh' : IsBimodHom N N 0 (-1) h'
  f_d : ∀ m, f (M.d m) = N.d (f m)
  g_d : ∀ m, g (N.d m) = M.d (g m)
  gf : ∀ m, g (f m) - m = M.d (h m) + h (M.d m)
  fg : ∀ m, f (g m) - m = N.d (h' m) + h' (N.d m)

end BimoduleComplex

end Soergel
