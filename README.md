# Both dimensions of a universal grid must grow linearly

## Original statement

If a $w\times h$ integer grid is universal for order $n$, then $3w\ge n$ and $3h\ge n$.

## Source or original work

Bannister, Cheng, Devanny and Eppstein credit Dolev, Leighton and Trickey for the nested triangle obstruction. TOPP cites the side bounds stated by Chrobak and Karloff.

## Definitions and assumptions

A universal set for order $n$ is a finite set in the real plane on which every simple planar graph on $n$ vertices admits an injective straight-line drawing. Edges meet only at common endpoints. No other vertex lies on an edge. The subset and labeling may depend on the graph. The grid has $w$ consecutive columns and $h$ consecutive rows of integer points, starting at zero.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Smallest Universal Set of Points for Planar Graphs

https://raw.githubusercontent.com/edemaine/topp/f351b28cdf824f3863ab526ae230303789cee27f/Problems/P.000045

File SHA-256: edc30dc36e83a6cfaa69260e249ca7a4b78769e4ff2eec25470df2d986c676bb

Problem 45, Partial results, grid dimensions

However, any universal set of points forming a grid
must have size at least $n/3 \times n/3$ \cite{ck-lbsus-89}.
