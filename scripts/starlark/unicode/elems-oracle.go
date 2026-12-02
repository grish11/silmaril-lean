// Pinned Starlark-Go byte-element control for string.elems.
package main

import (
	"fmt"

	"go.starlark.net/starlark"
)

func main() {
	thread := &starlark.Thread{Name: "string elems byte control"}
	for _, input := range []string{"é🙂", "Aé🙂z", ""} {
		method, err := starlark.String(input).Attr("elems")
		if err != nil {
			panic(err)
		}
		value, err := starlark.Call(thread, method, nil, nil)
		if err != nil {
			panic(err)
		}
		seq, ok := value.(starlark.Indexable)
		if !ok {
			panic("string.elems is not indexable")
		}

		indexed := make([]int, seq.Len())
		for i := 0; i < seq.Len(); i++ {
			fragment, ok := seq.Index(i).(starlark.String)
			if !ok || len(fragment) != 1 {
				panic("string.elems index is not one byte")
			}
			indexed[i] = int(string(fragment)[0])
		}

		iterated := make([]int, 0, seq.Len())
		iter := value.(starlark.Iterable).Iterate()
		var item starlark.Value
		for iter.Next(&item) {
			fragment, ok := item.(starlark.String)
			if !ok || len(fragment) != 1 {
				panic("string.elems iteration is not one byte")
			}
			iterated = append(iterated, int(string(fragment)[0]))
		}
		iter.Done()

		fmt.Printf("%q len=%d index=%v iter=%v\n", input, seq.Len(), indexed, iterated)
	}
}
