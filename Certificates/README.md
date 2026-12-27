# Certificates

The computational part of the proof: exact data on which the Lean kernel evaluates the checkers of
[LeanCode](../LeanCode). This folder holds the data, 9,201 Lean modules in 68 compressed files,
together 1,144 MB.

## The proof for 26 points

| Files | What they establish | Modules | MB | Main theorems |
| --- | --- | ---: | ---: | --- |
| [AngleTables](N26/AngleTables.tar.xz) | Tables of bounds for the angles of a spherical triangle, at the nodes of ten grids with 16 to 128 levels and 12 to 64 parts (files `T…`), and the same numbers in the packed forms that the certificates use (files `CT…`, `PT…`, `BT…`, `LB…`, `CG…`) (Section 4) | 69 | 1.0 | `N26.T64.cov`, `N26.CG16.ok` |
| [Degrees](N26/Degrees.tar.xz) | Weights which show that there are neither two vertices of degree 3 nor two of degree 8 (files `Two…`) and that there is no vertex of degree 3 (files `Link…`); prices of the triangles for the degrees of their vertices and of the opposite vertices (`Opp`); the bounds for a vertex of degree 8 with its second ring, for all possible words of the degrees of its neighbours (files `Hub8/…`, `Gate8`) (Sections 5 and 9) | 86 | 1.6 | `N26.Opp.prices`, `N26.words8` |
| [VertexStars](N26/VertexStars.tar.xz) | Bounds for the cost of single stars, pairs of adjacent stars and stars with the stars of the neighbours, for all possible degrees (files `Star/F…` and `Star/G…` for two costs), and the check of the three prices for the 58 searched classes and of the 12 classes that the prices exclude (files `Star/C…`) (Section 6) | 293 | 1.5 | `N26.Star.rowsF`, `N26.Star.rowsG` |
| [Search-01](N26/Search-01.units) to [Search-41](N26/Search-41.units) | The stored search. Each file `B/C…` treats a part of the search of one class of degrees, each file `B/E…` a part of the search from a vertex of degree 8; the files whose names end with `S` contain the states from which the parts start. Every triangulation that the search leaves is in the list of 228,017 triangulations with degrees 4 to 7, or in the list of 29,067 with a vertex of degree 8 (Sections 6, 7 and 9) | 4,775 | 522.6 | `N26.search`, `N26.search8` |
| [SearchTables](N26/SearchTables.tar.xz) | The tables of the prices for each class (files `B/C…T`), the lists of the triangulations (files `B/M…`), and the modules that put the parts of the search together (`B/All`, `B/Search8`) (Sections 6 and 9) | 360 | 2.7 | `N26.search`, `N26.search8` |
| [Exclusion-1](N26/Exclusion-1.tar.xz), [Exclusion-2](N26/Exclusion-2.tar.xz) | The certificates of the triangulations that are excluded by one certificate each with a table with 16 or 32 parts: 224,665 of the first list and 29,059 of the second one (Sections 8 and 9) | 272 | 38.9 | `N26.out`, `N26.outE` |
| [Trees-01](N26/Trees-01.trees) to [Trees-12](N26/Trees-12.trees) | The trees of boxes with their certificates (files `KB…`, `KG…`, `KT…`) for the other 3,351 triangulations of the first list and the other 8 of the second one; for 701 of these triangulations one certificate with a finer table is enough. For the first triangulation, that of the best configuration, the boxes lead to the neighbourhood of the configuration (Sections 9, 10 and 11) | 1,775 | 468.5 | `N26.into0` |
| [Neighbourhood](N26/Neighbourhood.tar.xz) | The local certificate (`LocData`); the last 148 boxes of the triangulation of the best configuration: 146 are impossible and two lie in the neighbourhood (files `Lr…`); the last 45 boxes of two other triangulations, which are impossible (files `Lx…`) (Sections 10, 11 and 13) | 30 | 0.6 | `N26.local_unique`, `N26.near` |

The third column gives the number of modules, the fourth the size of the files. The modules have
4,563 MB in unpacked form. The theorems are in the modules of the archives or in the modules of
[LeanCode/N26](../LeanCode/N26) that import them.

## The proof for 27 points

The proof for 26 points uses the theorem for 27 points. These are the archives of the repository for
27 points without any change. The modules have 160 MB in unpacked form.

| Archive | What it establishes | Modules | MB | Main theorems |
| --- | --- | ---: | ---: | --- |
| [AngleTables](N27/AngleTables.tar.xz) | Tables of bounds for the angles of a spherical triangle, at the nodes of grids with 16, 32 and 64 levels (files `T…`), and the same numbers in the packed forms that the certificates use (files `CT…`, `PT…`, `BT…`, `LB…`) | 26 | 0.3 | `N27.T64.cov`, `N27.PT64.tabs` |
| [Degrees](N27/Degrees.tar.xz) | Prices of the triangles for the degrees of their vertices and of the opposite vertices (`Opp`), and the possible neighbourhoods of a vertex of degree 8 (files `Hub8`, `Gate8…`) | 5 | 0.01 | `N27.Opp.prices`, `N27.words8` |
| [VertexStars](N27/VertexStars.tar.xz) | Bounds for the cost of single stars, pairs of adjacent stars and stars with the stars of the neighbours, for all possible degrees (files `Star/F…` and `Star/G…` for two costs), and the check of the prices for the 23 searched classes and for 17 classes that the prices exclude (files `Star/C…`) | 202 | 1.1 | `N27.stars`, `N27.none` |
| [Triangulations-1](N27/Triangulations-1.tar.xz), [Triangulations-2](N27/Triangulations-2.tar.xz), [Triangulations-3](N27/Triangulations-3.tar.xz) | The stored search in the 23 classes of degrees. Every triangulation that it leaves is in a list of 4,269 triangulations with degrees 4 to 7 (4,263 of them occur) or in a list of 40 with a vertex of degree 8 | 1,197 | 76.0 | `N27.search_geo`, `N27.search8` |
| [Exclusion](N27/Exclusion.tar.xz) | The certificates for the triangulations of the lists. In the first list 4,216 are excluded by one certificate each and 52 by trees of boxes; those of the second list are excluded by one certificate each. For the first triangulation, that of the best configuration, the boxes lead to the neighbourhood of the configuration | 105 | 28.9 | `N27.out`, `N27.outE`, `N27.into0` |
| [Neighbourhood](N27/Neighbourhood.tar.xz) | The local certificate (`LocData`), and the last four boxes: three are empty and one lies in the neighbourhood (files `Lr…`) | 6 | 0.08 | `N27.local_unique`, `N27.near` |

## The modules

A data module contains natural numbers, in decimal or hexadecimal notation or as text over an
alphabet of 64 characters (`packed "…"`, `packedB "…"`), definitions that arrange them, and theorems
of the form `check data = true := by decide +kernel`, which the Lean kernel proves by evaluating a
checker on the data. Almost all of these modules were written by programs. Their headers often name
the program; the programs are not part of this repository, and nothing in the verification depends
on them: Lean checks the modules as they are.

## The form of the files

Most files are archives of modules (`tar.xz`). Two kinds of files have a form of their own, because
the modules contain many numbers that can be computed from the others.

The files `Search-….units` hold the modules of the search. Such a module contains the steps of the
search, the states that they lead to, the prices, and the numbers for the arguments that end the
search early. The file holds only the steps and those numbers that do not follow from them, in an
arithmetic code. `unpack.py` repeats the search and computes the rest.

The files `Trees-….trees` hold the modules of the trees of boxes. A certificate consists of the
weights, of the numbers for the edges, and of an upper bound for each face. The bound is the maximum
of a sum of entries of the tables. The file leaves out the bounds, and `unpack.py` computes them
again.

The programs are in the folder [programs](programs): `unitdata.py` and `units.c` for the search,
`treedata.py` and `bounds.c` for the trees, `native.py`, which compiles the C programs, and
`zpack.c`, a part of the library zlib 1.2.11, which compresses the numbers in the modules in exactly
the same way on every computer. Nothing has to be trusted here: `unpack.py` writes a module only if
its SHA-256 is that of the manifest, and Lean checks every module.

## Unpacking

Lean needs the data modules as `.lean` files in [LeanCode/N26](../LeanCode/N26) and
[LeanCode/N27](../LeanCode/N27). From the root of the repository:

```sh
python3 unpack.py
```

This writes the modules and then compares every Lean module below `LeanCode` with
[MANIFEST.sha256](MANIFEST.sha256). The manifest lists the SHA-256 of the 9,522 modules of the three
libraries, of a data module in its unpacked form. `python3 unpack.py --check` only compares the
modules, and `python3 unpack.py --clean` removes the unpacked modules again. It needs Python 3 and a
C compiler and takes eleven minutes on eight processors.
