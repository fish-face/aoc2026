instance : ToString (Array ByteArray) where
  toString
  | self => self.map (·.toList.map Char.ofUInt8 |> String.ofList)
      |>.toList
      |> String.intercalate "\n"
